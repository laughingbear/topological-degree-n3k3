"""P364 library: F5 and sub-families of it, built straight from a real path (as p362/f5lib.py), plus the parity tiling.
Families (faces T(a,b) = {a-1,a,a+1} u {b-1,b,b+1}):
  F5   : windows (b = a+3) and all blocks with b - a >= 5
  par  : only the parity faces, a odd and b even (b - a odd): windows T(2s-1,2s+2) and blocks T(2s-1,2t), t >= s+2.
         These are exactly the faces that contain the tiles of the parity tiling."""
import itertools, numpy as np, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p362'))
from f5lib import crossing, cycle_of
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def faces(N, mode='F5'):
    out = []
    for a in range(1, N - 1):
        for b in range(a + 3, N - 1):
            d = b - a
            if not (d == 3 or d >= 5): continue
            if mode == 'F5': out.append((a, b))
            elif mode == 'par' and a % 2 == 1 and b % 2 == 0: out.append((a, b))
            elif mode == 'Wpar' and ((a % 2 == 1 and b % 2 == 0) or d == 3): out.append((a, b))
    return out
def setup(g, mode='F5'):
    g = np.asarray(g, float); N = len(g); pairs = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            Q = (i - 1, i, j - 1, j)
            if crossing(g, Q): pairs[sum(1 << x for x in Q)] = ((i, j), -int(np.sign(np.linalg.det([g[i], g[j - 1], g[j]]))))
    rels, meta, cycles = [], [], {}
    for a, b in faces(N, mode):
        T = (a - 1, a, a + 1, b - 1, b, b + 1); cyc = cycle_of(g, T); cycles[(a, b)] = cyc
        for sub in itertools.combinations(range(len(cyc)), 4):
            rels.append(tuple(cyc[s] for s in sub)); meta.append((a, b))
    return pairs, rels, meta, cycles
def solve(g, mode='F5'):
    pairs, rels, meta, cycles = setup(g, mode)
    names = sorted(set(pairs) | {F for q in rels for F in q}); idx = {F: t for t, F in enumerate(names)}
    c = np.zeros(len(names))
    for F, (_, s) in pairs.items(): c[idx[F]] = -s
    if rels:
        rows, cols, vals = [], [], []
        for r, q in enumerate(rels):
            for p, F in enumerate(q): rows += [2*r, 2*r+1]; cols += [idx[F], idx[F]]; vals += [(-1)**p, -(-1)**p]
        M = coo_matrix((vals, (rows, cols)), shape=(2*len(rels), len(names))).tocsr()
        res = linprog(c, A_ub=M, b_ub=2*np.ones(2*len(rels)), bounds=[(-1, 1)]*len(names), method='highs')
        mu = -res.ineqlin.marginals
    else:
        res = linprog(c, bounds=[(-1, 1)]*len(names), method='highs'); mu = np.zeros(0)
    assert res.status == 0
    eta = {F: res.x[idx[F]] for F in names}
    return dict(val=-res.fun, pairs=pairs, rels=rels, meta=meta, cycles=cycles, names=names, eta=eta, mu=mu, U=len(pairs))
def tiles(k):
    T = []
    for s in range(1, k + 1):
        T.append((('S', s), [(2*s-1, 2*s+1)], 1))
        for t in range(s + 1, k + 1):
            T.append((('C', s, t), [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)], 2))
    return T
def mask(i, j): return sum(1 << x for x in (i-1, i, j-1, j))
def tile_report(sol, N):
    """sigma(tile) = sum of iota*eta over the crossing pairs of each tile, at the LP optimum."""
    k = (N - 2) // 2; P = sol['pairs']; e = sol['eta']; out = []
    for name, q, nom in tiles(k):
        cr = [p for p in q if mask(*p) in P]
        sig = sum(P[mask(*p)][1] * e[mask(*p)] for p in cr)
        out.append((name, len(cr), nom, sig))
    return out
def rand_path(N, rng):
    g = rng.normal(size=(N, 3)); return g / np.linalg.norm(g, axis=1)[:, None]
def zk(N):
    p = [l+1 if l % 2 == 0 else l-1 for l in range(N)]
    return np.array([[(-1)**l * x for x in (1-(p[l]+1)**2, 2*(p[l]+1), 1+(p[l]+1)**2)] for l in range(N)], float)
