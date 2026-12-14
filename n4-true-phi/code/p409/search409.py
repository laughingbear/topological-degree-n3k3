"""P409 adversarial search for a (P2end) violation: maximise D(g) = X^(gamma) - X^(gamma[:-2]) - (B(n) - B(n-2)) over paths g by local
search (float heuristics X^ = opt_h lower bounds from p407/gen407.py with restarts; X^(gamma[:-2]) UNDER-estimates Phi(gamma[:-2]), so a
float D >= 1 is only a candidate: candidates are re-decided EXACTLY by p409/peel409b.py).  Also tracks the (P1end) float violation.
usage: python p409/search409.py N SEED NRESTARTS STEPS OUT.json      (cwd math-lab/)"""
import sys, os, json, math, time
import numpy as np
N, SEED, NRES, STEPS, OUT = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
H = os.path.dirname(os.path.abspath(__file__)); rng = np.random.default_rng(SEED)
LOG = open(os.path.join(H, 'out', 'search409_N%d_s%d.log' % (N, SEED)), 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python p409/search409.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
def B_of(n): return sum((m + 1) // 2 for m in range(1, n - 1))
n = N - 1; D2 = B_of(n) - B_of(n - 2); C1 = (n - 1) // 2
def det3v(a, b, c): return np.einsum('ij,ij->i', a, np.cross(b, c))
def pairs(g):
    M = len(g); PI = np.array([(i - 1, i, j - 1, j) for i in range(1, M) for j in range(i + 2, M)])
    a, b, c, d = g[PI[:, 0]], g[PI[:, 1]], g[PI[:, 2]], g[PI[:, 3]]
    dep = np.stack([det3v(b, c, d), -det3v(a, c, d), det3v(a, b, d), -det3v(a, b, c)], 1)
    if np.abs(dep).min() < 1e-7: return None
    pos = (dep > 0).all(1); neg = (dep < 0).all(1); cr = pos | neg; sg = np.where(pos, 1.0, -1.0)[cr]
    return PI[cr], dep[cr] * sg[:, None], -sg
def Xval(P, h):
    lab, al, io = P
    if len(io) == 0: return 0
    v = (al * h[lab]).sum(1)
    if np.abs(v).min() < 1e-10: return None
    return int(round((io * np.sign(v)).sum()))
def opt_h(P, h, M, sweeps=8):
    lab, al, io = P; h = h.copy()
    if len(io) == 0: return h
    for _ in range(sweeps):
        improved = False
        for l in rng.permutation(M):
            rows, cols = np.nonzero(lab == l)
            if len(rows) == 0: continue
            v = (al * h[lab]).sum(1); a = al[rows, cols]; rest = v[rows] - a * h[l]
            other = (io * np.sign(v)).sum() - (io[rows] * np.sign(v[rows])).sum()
            bp = np.sort(-rest / a); cand = np.r_[bp[0] - 1.0, (bp[:-1] + bp[1:]) / 2, bp[-1] + 1.0]
            vals = other + (io[rows][None, :] * np.sign(a[None, :] * cand[:, None] + rest[None, :])).sum(1)
            cur = other + (io[rows] * np.sign(v[rows])).sum(); j = int(np.argmax(vals))
            if vals[j] > cur + 0.5: h[l] = cand[j]; improved = True
        if not improved: break
    sc = np.abs(h).max(); return h / sc if sc > 0 else h
def phihat(g, restarts, h0=None):
    P = pairs(g)
    if P is None: return None, None
    best = (-10 ** 9, None); M = len(g)
    starts = ([h0] if h0 is not None else []) + [rng.normal(size=M) for _ in range(restarts)]
    for h in starts:
        h = opt_h(P, h, M); X = Xval(P, h)
        if X is not None and X > best[0]: best = (X, h)
    return best
def unit(x): return x / np.linalg.norm(x, axis=-1, keepdims=True)
def score(g, hfull=None):
    Xf, hf = phihat(g, 3, hfull)
    if Xf is None: return None
    Xe, _ = phihat(g[:-2], 6, None if hf is None else hf[:-2]); Xo, _ = phihat(g[:-1], 4, None if hf is None else hf[:-1])
    if Xe is None or Xo is None: return None
    return Xf - Xe - D2, Xf - Xo - C1, Xf, Xe, Xo, hf
out = []; t0 = time.time()
for r in range(NRES):
    while True:
        g = unit(rng.normal(size=(N, 3))); sc = score(g)
        if sc is not None: break
    best = sc; stall = 0; step = 0
    while step < STEPS and stall < 150:
        step += 1
        g2 = g.copy(); l = int(rng.integers(N)); g2[l] = unit(g2[l] + rng.normal(scale=rng.choice([0.03, 0.15, 0.6]), size=3))
        sc2 = score(g2, best[5])
        if sc2 is None: stall += 1; continue
        if sc2[0] > best[0] or (sc2[0] == best[0] and sc2[2] >= best[2]):
            stall = 0 if sc2[0] > best[0] else stall + 1; g, best = g2, sc2
        else: stall += 1
    out.append(dict(N=N, cls='search', par=dict(seed=SEED, restart=r, D2float=int(best[0]), D1float=int(best[1]), Xf=int(best[2]), Xe=int(best[3]), Xo=int(best[4])),
                    g=[[float(z).hex() for z in row] for row in g]))
    log('restart %d: float D2 %+d (X %d, X[:-2] %d, bound %d) | float D1 %+d (X[:-1] %d, bound %d) | steps %d | %.0f s'
        % (r, best[0], best[2], best[3], D2, best[1], best[4], C1, step, time.time() - t0))
    json.dump(out, open(OUT, 'w'))
log('done: %d restarts; float D2 >= 1 on %d' % (NRES, sum(o['par']['D2float'] >= 1 for o in out)))
