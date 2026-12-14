"""P407 sample generator (prereg 2026-12-12 10:38 PT).  Classes per k: R random Gaussian paths; S search-found paths (random start, local
search on (g, h) maximising X + lam*U, the final g kept); C perturbed Theorem C planar paths (vertex 0) at noise scales.
Float only; the paths are re-signed exactly by exact407.py.  usage: python p407/gen407.py K SEED NPER   (cwd work/)"""
import sys, os, json, math, time
import numpy as np
K, SEED, NPER = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
H407 = os.path.dirname(os.path.abspath(__file__)); rng = np.random.default_rng(SEED); N = 2 * K + 2; K2 = K * K
LOG = open(os.path.join(H407, 'out', 'gen407_k%d.log' % K), 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python p407/gen407.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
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
def add(cls, par, g):
    P = pairs(g)
    if P is None: return False
    out.append(dict(k=K, cls=cls, par=par, U_float=int(len(P[2])), g=[[float(z).hex() for z in r] for r in g])); return True
n = 0
while n < NPER: n += add('R', None, unit(rng.normal(size=(N, 3))))
lams = [0.001, 0.25, 0.5, 1.0]
for q in range(NPER):
    lam = lams[q % 4]; t0 = time.time()
    while True:
        g = unit(rng.normal(size=(N, 3))); P = pairs(g)
        if P is not None: break
    h = opt_h(P, rng.normal(size=N)); X = Xval(P, h) or 0; obj = X + lam * len(P[2]); stall = 0
    while stall < 300:
        g2 = g.copy(); l = int(rng.integers(N)); g2[l] = unit(g2[l] + rng.normal(scale=rng.choice([0.02, 0.1, 0.5]), size=3))
        P2 = pairs(g2)
        if P2 is None: stall += 1; continue
        h2 = opt_h(P2, h); X2 = Xval(P2, h2)
        if X2 is None: stall += 1; continue
        o2 = X2 + lam * len(P2[2])
        if o2 >= obj: stall = 0 if o2 > obj else stall + 1; g, h, P, X, obj = g2, h2, P2, X2, o2
        else: stall += 1
    add('S', dict(lam=lam, X_float=int(X)), g)
g0 = thmC_planar(K)
for q in range(NPER):
    sc = [0.003, 0.01, 0.03, 0.1][q % 4]
    while not add('C', dict(scale=sc), unit(g0 + rng.normal(scale=sc, size=g0.shape))): pass
json.dump(out, open(os.path.join(H407, 'out', 'samples407_k%d.json' % K), 'w'))
import collections
log('k %d: %d samples; U - k^2 by class: %s' % (K, len(out), {c: sorted(collections.Counter(s['U_float'] - K2 for s in out if s['cls'] == c).items()) for c in 'RSC'}))
log('S float X - k^2 by lam: %s' % {l: sorted(collections.Counter(s['par']['X_float'] - K2 for s in out if s['cls'] == 'S' and s['par']['lam'] == l).items()) for l in lams})
