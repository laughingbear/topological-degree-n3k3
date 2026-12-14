"""P408 generator (prereg 2026-12-12 10:44 PT): paths with U > k^2 and high X.  Random start, local search on (g, h) maximising
X - 10 max(0, k^2 + e - U) (force U >= k^2 + e, then push X); final g kept.  usage: python p408/gen408.py K SEED NPER_PER_E   (cwd work/)"""
import sys, os, json, math, time
import numpy as np
K, SEED, NPER = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
H407 = os.path.dirname(os.path.abspath(__file__)); rng = np.random.default_rng(SEED); N = 2 * K + 2; K2 = K * K
LOG = open(os.path.join(H407, 'out', 'gen408_k%d.log' % K), 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python p408/gen408.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
PI = np.array([(i - 1, i, j - 1, j) for i in range(1, N) for j in range(i + 2, N)])
def det3v(a, b, c): return np.einsum('ij,ij->i', a, np.cross(b, c))
def pairs(g):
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
def opt_h(P, h, sweeps=6):
    lab, al, io = P; h = h.copy()
    if len(io) == 0: return h
    for _ in range(sweeps):
        improved = False
        for l in rng.permutation(N):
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
def unit(x): return x / np.linalg.norm(x, axis=-1, keepdims=True)
def thmC_planar(k, v=0):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[v]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    order = [(v + 1 + l) % V for l in range(V - 1)]; P = C[order]; G = P @ B.T; nG = np.linalg.norm(G, axis=1)
    return G / nG[:, None]
out = []
ES = [1, 2, 3, 5, 8]
for e in ES:
    for q in range(NPER):
        while True:
            g = unit(rng.normal(size=(N, 3))); P = pairs(g)
            if P is not None: break
        h = opt_h(P, rng.normal(size=N)); X = Xval(P, h) or 0
        f = lambda X, U: X - 10 * max(0, K2 + e - U)
        obj = f(X, len(P[2])); stall = 0
        while stall < 400:
            g2 = g.copy(); l = int(rng.integers(N)); g2[l] = unit(g2[l] + rng.normal(scale=rng.choice([0.02, 0.1, 0.5]), size=3))
            P2 = pairs(g2)
            if P2 is None: stall += 1; continue
            h2 = opt_h(P2, h); X2 = Xval(P2, h2)
            if X2 is None: stall += 1; continue
            o2 = f(X2, len(P2[2]))
            if o2 >= obj: stall = 0 if o2 > obj else stall + 1; g, h, P, X, obj = g2, h2, P2, X2, o2
            else: stall += 1
        out.append(dict(k=K, cls='E', par=dict(e=e, X_float=int(X)), U_float=int(len(P[2])), g=[[float(z).hex() for z in r] for r in g]))
json.dump(out, open(os.path.join(H407, 'out', 'samples408_k%d.json' % K), 'w'))
import collections
log('k %d: %d paths; (target e, U - k^2) counts: %s' % (K, len(out), sorted(collections.Counter((s['par']['e'], s['U_float'] - K2) for s in out).items())))
log('float X - k^2 among U > k^2: %s' % sorted(collections.Counter(s['par']['X_float'] - K2 for s in out if s['U_float'] > K2).items()))
