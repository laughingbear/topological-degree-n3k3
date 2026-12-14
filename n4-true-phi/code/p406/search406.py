"""P406 (C) (prereg 2026-12-12 10:04 PT): adversarial float search for planar paths g (N = 2k+2 unit vectors in R^3) and heights h
maximising X(g, h) = sum over crossing pairs of iota * sign(alpha . h) (2D model, conventions of lib15 / model2d.pair_table),
tie-break toward large U (objective X + 0.001 U).  Heights: exact 1-D line search per coordinate (X is piecewise constant in one
height; every breakpoint interval is evaluated at its midpoint).  Paths: one-vector Gaussian moves, accept if the objective does
not drop; restarts from random paths or from the planar path of a Theorem C map at a vertex.  Saves every state with X > k^2
(would contradict R1*) and states with X = k^2 and U > k^2 (would contradict (T)); these are re-verified EXACTLY by verify406.py.
usage: python p406/search406.py K SEED SECONDS        (cwd work/)"""
import sys, os, json, time, math
import numpy as np
K, SEED, T = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); MODE = sys.argv[4] if len(sys.argv) > 4 else 'mixed'   # 'random' = no Theorem C starts (P406 addendum)
HERE = os.path.dirname(os.path.abspath(__file__)); TAG = 's406_k%d_s%d' % (K, SEED) + ('' if MODE == 'mixed' else '_' + MODE)
LOG = open(os.path.join(HERE, 'out', TAG + '.log'), 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python p406/search406.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
rng = np.random.default_rng(SEED); N = 2 * K + 2; K2 = K * K
PI = np.array([(i - 1, i, j - 1, j) for i in range(1, N) for j in range(i + 2, N)])
def det3v(a, b, c): return np.einsum('ij,ij->i', a, np.cross(b, c))
def pairs(g):
    a, b, c, d = g[PI[:, 0]], g[PI[:, 1]], g[PI[:, 2]], g[PI[:, 3]]
    dep = np.stack([det3v(b, c, d), -det3v(a, c, d), det3v(a, b, d), -det3v(a, b, c)], 1)
    if np.abs(dep).min() < 1e-9: return None
    pos = (dep > 0).all(1); neg = (dep < 0).all(1); cr = pos | neg
    sg = np.where(pos, 1.0, -1.0)[cr]
    return PI[cr], dep[cr] * sg[:, None], -sg          # labels, alpha, iota
def Xval(P, h):
    lab, al, io = P
    if len(io) == 0: return 0
    v = (al * h[lab]).sum(1)
    if np.abs(v).min() < 1e-10: return None
    return int(round((io * np.sign(v)).sum()))
def opt_h(P, h, sweeps=6):
    lab, al, io = P; h = h.copy()
    for _ in range(sweeps):
        improved = False
        for l in rng.permutation(N):
            rows, cols = np.nonzero(lab == l)
            if len(rows) == 0: continue
            v = (al * h[lab]).sum(1); a = al[rows, cols]; rest = v[rows] - a * h[l]
            other = (io * np.sign(v)).sum() - (io[rows] * np.sign(v[rows])).sum()
            bp = np.sort(-rest / a); cand = np.r_[bp[0] - 1.0, (bp[:-1] + bp[1:]) / 2, bp[-1] + 1.0]
            cand = cand[np.abs(cand - h[l]) > 0] if len(cand) > 1 else cand
            vals = other + (io[rows][None, :] * np.sign(a[None, :] * cand[:, None] + rest[None, :])).sum(1)
            cur = other + (io[rows] * np.sign(v[rows])).sum()
            j = int(np.argmax(vals))
            if vals[j] > cur + 0.5:
                h[l] = cand[j]; improved = True
        if not improved: break
    sc = np.abs(h).max(); return h / sc if sc > 0 else h
def unit(x): return x / np.linalg.norm(x, axis=-1, keepdims=True)
def thmC_planar(k, v):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[v]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    order = [(v + 1 + l) % V for l in range(V - 1)]; P = C[order]; G = P @ B.T; nG = np.linalg.norm(G, axis=1)
    return G / nG[:, None], (P @ M) / nG
def start():
    if MODE == 'mixed' and rng.random() < 0.5:
        g, h = thmC_planar(K, int(rng.integers(0, 2 * K + 3)))
        g = unit(g + rng.normal(scale=rng.choice([0.0, 0.01, 0.05]), size=g.shape)); h = h + rng.normal(scale=0.01, size=N)
        return g, h, 'thmC'
    return unit(rng.normal(size=(N, 3))), rng.normal(size=N), 'random'
perrest = []; t0 = time.time(); saved = []; best_any = -10 ** 9; nsteps = 0; nrest = 0; tight_U = {}; hist = {}
while time.time() - t0 < T:
    g, h, kind = start(); P = pairs(g)
    if P is None: continue
    h = opt_h(P, h); X = Xval(P, h)
    if X is None: continue
    nrest += 1; U = len(P[2]); obj = X + 0.001 * U; stall = 0; rbest = (X, U)
    while stall < 400 and time.time() - t0 < T:
        nsteps += 1; g2 = g.copy(); l = int(rng.integers(N))
        g2[l] = unit(g2[l] + rng.normal(scale=rng.choice([0.01, 0.05, 0.2, 1.0]), size=3))
        P2 = pairs(g2)
        if P2 is None: stall += 1; continue
        h2 = opt_h(P2, h + rng.normal(scale=0.02, size=N) * (rng.random() < 0.3))
        X2 = Xval(P2, h2)
        if X2 is None: stall += 1; continue
        U2 = len(P2[2]); obj2 = X2 + 0.001 * U2
        if obj2 >= obj:
            stall = 0 if obj2 > obj else stall + 1
            g, h, P, X, U, obj = g2, h2, P2, X2, U2, obj2
            rbest = max(rbest, (X, U))
            hist[X - K2] = hist.get(X - K2, 0) + 1
            if X > K2 or (X == K2 and U > K2):
                key = (X, U); tight_U[key] = tight_U.get(key, 0) + 1
                if tight_U[key] <= 5 and len(saved) < 200:
                    saved.append(dict(X=X, U=U, g=[[float(z).hex() for z in r] for r in g], h=[float(z).hex() for z in h], kind=kind))
                    log('  %.0f s: X %d (k^2 %d), U %d, start %s  -> saved #%d' % (time.time() - t0, X, K2, U, kind, len(saved)))
        else:
            stall += 1
        best_any = max(best_any, X)
    perrest.append((kind,) + rbest)
log('done: %d restarts, %d steps, %.0f s; best X found %d (k^2 = %d)' % (nrest, nsteps, time.time() - t0, best_any, K2))
log('accepted-state histogram of X - k^2 (top): %s' % sorted(hist.items())[-6:])
log('(X, U) with X >= k^2 and U > k^2 or X > k^2: %s' % sorted(tight_U.items()))
import collections
log('per-restart best (X - k^2, U - k^2) counts by start kind: %s' % sorted(collections.Counter((kd, x - K2, u - K2) for kd, x, u in perrest).items())[-12:])
json.dump(dict(K=K, seed=SEED, mode=MODE, perrest=perrest, saved=saved, best=best_any, hist={str(a): b for a, b in hist.items()}), open(os.path.join(HERE, 'out', TAG + '.json'), 'w'))
