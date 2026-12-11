"""Own attack on (V1') with c = 1: look for a generic polygon with fx(v) >= 2 at EVERY vertex.  Surrogate objective
S = sum_v max(0, 2 - fx(v)) (0 <=> success), ties broken by -sum_v fx.  Annealing from random / Theorem C / package maps.
Mode 'near': moves rejected unless deg >= D - (k-1) (the P343/P344 regime); 'free': no degree constraint.
Usage: python3 -I t7_v1prime_attack.py V seconds mode"""
import sys, time, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
V, SEC, MODE = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]; TH = int(sys.argv[4]) if len(sys.argv) > 4 else 2
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/'
FA = facet_array(V); F = len(FA); k = (V - 3) // 2; h = h_of(V); D = D_of(V); R = np.array(rows(V))
NOTIN = ~np.array([[v in t for v in range(V)] for t in FA])          # (F,V)
def fxall(C):
    M = C[FA]; s = np.sign(np.linalg.det(M)); Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))
    L = np.einsum('fij,vj->fvi', Minv, C)                                  # (F,V,4)
    fixed = NOTIN & ((L > 0).all(2) | (L < 0).all(2))                      # (F,V)
    WP = (fixed & (s > 0)[:, None]).astype(int)[R].sum(1)                  # (V rows, V vertices)
    fx = np.maximum(WP - h, 0).sum(0)
    # degree via Theorem L at a fixed generic u (cheap): use u = unit random fixed
    return fx, s
U0 = unit(np.random.default_rng(0).standard_normal((1, 4)))[0]
def deg_fast(C, s):
    return int((s * in_cone(C, U0[None])[:, 0]).sum())
def score(C):
    fx, s = fxall(C); d = deg_fast(C, s)
    return float(np.maximum(0, TH - fx).sum()) - 1e-3 * fx.sum(), fx, d
rng = np.random.default_rng(int(time.time() * 1000) % 2**32)
starts = [('random', None), ('thmc', None)]
import glob
for f in sorted(glob.glob(PK + f'*/*V{V}_*.npy')) + sorted(glob.glob(PK + f'*/*V{V}.npy')): starts.append(('file', f))
best_overall = None; t_all = time.time()
per = SEC / len(starts)
for kind, f in starts:
    if kind == 'random': C = random_map(V, rng)
    elif kind == 'thmc': C = orient(thmC(V) @ np.linalg.qr(rng.standard_normal((4, 4)))[0])
    else: C = orient(np.load(f))
    sc, fx, d = score(C)
    if MODE == 'near' and d < D - (k - 1):
        continue
    cur = (sc, C, fx, d); best = cur; t0 = time.time(); it = 0
    while time.time() - t0 < per:
        it += 1; frac = (time.time() - t0) / per; T = 0.6 * (1 - frac) + 0.02; sig = 0.3 * (1 - frac) + 0.02
        C2 = cur[1].copy(); vs = rng.choice(V, rng.integers(1, 3), replace=False); C2[vs] += sig * rng.standard_normal((len(vs), 4)); C2 = unit(C2)
        sc2, fx2, d2 = score(C2)
        if MODE == 'near' and d2 < D - (k - 1): continue
        if sc2 <= cur[0] or rng.random() < np.exp((cur[0] - sc2) / T):
            cur = (sc2, C2, fx2, d2)
            if sc2 < best[0]: best = cur
    print(f"V={V} {MODE} start={kind if kind!='file' else f.split('code/')[1]}: best S={best[0]:.3f} min fx={best[2].min()} fx={best[2].tolist()} deg={best[3]} its={it}", flush=True)
    if best_overall is None or best[0] < best_overall[0]: best_overall = best
print(f"V={V} {MODE}: OVERALL min_v fx = {best_overall[2].min()}, fx = {best_overall[2].tolist()}, deg = {best_overall[3]} (D = {D})")
np.save(f'/home/claude/ref/v1p_{MODE}_V{V}_th{TH}.npy', best_overall[1])
