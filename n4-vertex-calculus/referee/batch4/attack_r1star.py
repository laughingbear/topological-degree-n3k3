"""Item 5 extra: short independent R1* attacks.
 (A) 4D anneal at V = 9, 11: maximise max_v x_v (deg >= 0 orientation) under deg >= D-1; objective = max x + 0.1 second + 0.01 sum.
 (B) open-path form at V = 7, 9: anneal the planar path gamma to maximise the EXACT max over heights Phi(gamma) (LP over
     sign patterns), i.e. an attack unrestricted in heights but restricted to the planar data visited.
"""
import sys, time, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from model2d import *
from check_p351_data import Phi_exact

_U = unit(np.random.default_rng(777).standard_normal((2, 4)))
def eval_all(C):
    """(x array in deg>=0 orientation, deg) or None."""
    V = len(C); FA = facets(V); M = C[FA]; det = np.linalg.det(M)
    if np.abs(det).min() < 1e-12: return None
    s = np.sign(det); Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))
    LU = np.einsum('fij,nj->fni', Minv, _U)
    if np.abs(LU).min() < 1e-10: return None
    dU = (s[:, None] * (LU > 0).all(2)).sum(0)
    if dU[0] != dU[1]: return None
    L = np.einsum('fij,vj->fvi', Minv, C)
    notv = ~(FA[:, :, None] == np.arange(V)[None, None, :]).any(1)
    if np.abs(L[notv]).min() < 1e-10: return None
    hit = notv & ((L > 0).all(2) | (L < 0).all(2))
    x = (hit * s[:, None]).sum(0).astype(int); d = int(dU[0])
    if d < 0: x, d = -x, -d
    return x, d

def attack4d(V, seconds, seed, start='random'):
    rng = np.random.default_rng(seed); k, D = kD(V); K2 = k * k
    def obj(x):
        m = np.sort(x)[::-1]; return m[0] + 0.1 * m[1] + 0.01 * x.sum()
    C = unit(rng.standard_normal((V, 4))) if start == 'random' else unit(thmC(V) + 0.05 * rng.standard_normal((V, 4)))
    ev = eval_all(C)
    while ev is None: C = unit(C + 1e-3 * rng.standard_normal(C.shape)); ev = eval_all(C)
    x, d = ev; phase = 'climb' if d < D - 1 else 'anneal'
    cur = (C, x, d, obj(x) if phase == 'anneal' else 10 * d + 0.1 * x.max())
    best_ex = -99; bylevel = {}; n = 0; t0 = time.time(); climb = None
    while time.time() - t0 < seconds:
        frac = (time.time() - t0) / seconds; T = 1.0 * (1 - frac) + 0.05; sig = 0.3 * (1 - frac) + 0.02
        C2 = cur[0].copy(); m = int(rng.integers(1, 3)); vs = rng.choice(V, m, replace=False)
        C2[vs] += sig * rng.standard_normal((m, 4)); C2 = unit(C2)
        ev = eval_all(C2)
        if ev is None: continue
        x2, d2 = ev; n += 1
        bylevel[d2] = max(bylevel.get(d2, -99), int(x2.max())); best_ex = max(best_ex, int(x2.max()) - K2)
        if x2.max() > K2: np.save(f'/home/claude/ref/out/VIOLATION_V{V}_s{seed}.npy', C2)
        if phase == 'climb':
            o2 = 10 * d2 + 0.1 * x2.max()
            if d2 >= D - 1: phase = 'anneal'; climb = round(time.time() - t0, 1); cur = (C2, x2, d2, obj(x2)); continue
            if o2 >= cur[3] or rng.random() < np.exp((o2 - cur[3]) / T): cur = (C2, x2, d2, o2)
            continue
        if d2 < D - 1: continue
        o2 = obj(x2)
        if o2 >= cur[3] or rng.random() < np.exp((o2 - cur[3]) / T): cur = (C2, x2, d2, o2)
    return dict(V=V, seed=seed, start=start, states=n, max_excess=best_ex, climb_s=climb, bylevel={a: bylevel[a] for a in sorted(bylevel) if a >= D - 3})

def attack_openpath(V, seconds, seed):
    rng = np.random.default_rng(seed); n = V - 2; k = (V - 3) // 2; n1 = n + 1
    g = unit(rng.standard_normal((n1, 3)))
    def val(g):
        tab = pair_table(g); Phi, m, h, U = Phi_exact(tab, max_flips=4)
        return (Phi if Phi is not None else U - 2 * 5) + 0.01 * U, Phi, U
    cur, Phi, U = val(g); best = (Phi, U, g.copy()); t0 = time.time(); ne = 0; hist = {}
    while time.time() - t0 < seconds:
        frac = (time.time() - t0) / seconds; T = 0.7 * (1 - frac) + 0.05; sig = 0.5 * (1 - frac) + 0.03
        g2 = g.copy(); m = int(rng.integers(1, 3)); idx = rng.choice(n1, m, replace=False)
        g2[idx] += sig * rng.standard_normal((m, 3)); g2 = unit(g2)
        try: v2, Phi2, U2 = val(g2)
        except Exception: continue
        ne += 1; hist[Phi2] = hist.get(Phi2, 0) + 1
        if v2 >= cur or rng.random() < np.exp((v2 - cur) / T):
            g, cur = g2, v2
            if Phi2 is not None and Phi2 > best[0]: best = (Phi2, U2, g2.copy())
    return best, ne, hist

if __name__ == '__main__':
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 60
    print('--- (A) 4D attack, deg >= D-1 ---')
    for V in ((9, 11) if len(sys.argv) <= 2 else ()):
        for seed, start in [(1, 'random'), (2, 'random'), (3, 'thmc')]:
            r = attack4d(V, secs, seed, start); print(r, flush=True)
    print('--- (B) open-path attack: anneal planar path, exact max over heights ---')
    for V in ([int(a) for a in sys.argv[2].split(',')] if len(sys.argv) > 2 else (7, 9)):
        k = (V - 3) // 2
        for seed in (1, 2):
            (Phi, U, g), ne, hist = attack_openpath(V, secs, seed)
            print(f'V={V} k^2={k*k}: best exact Phi(gamma) = {Phi} (U = {U}) over {ne} planar paths; Phi histogram {dict(sorted(hist.items(), key=lambda t: (t[0] is None, t[0])))}', flush=True)
            np.save(f'/home/claude/ref/out/openpath_best_V{V}_s{seed}.npy', g)
