"""P362: the F5 LP built directly from a real path (no Gale sphere), using P361 Lemma L1.
For T = {a-1,a,a+1} u {b-1,b,b+1} (window b = a+3, or block b >= a+5), the facets around the face E = [N] \ T are E u {u,v} for the pairs
{u,v} in T whose complement T \ {u,v} is crossing (one-sign dependence); consecutive facets share one of u, v, so these pairs form a cycle
graph on part of T (the hull of the Gale dual of g_T).  Relations: every cyclically ordered 4-subset q of each cycle, |a_q(eta)| <= 2.
Facets are named by their complement 4-set Q (bitmask).  Objective: sum over crossing pairs (i,j) of iota_ij eta, iota = -sign det(g_i,g_{j-1},g_j)
(equal to the sphere orientation up to one global sign, batch-4 register / batch-5 D3; the LP is symmetric under eta -> -eta).
Crossing pairs on no F5 cycle are free (contribute 1 each)."""
import itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def crossing(g, Q):
    a, b, c, d = (g[x] for x in Q)
    s = np.sign([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
    return bool((s == s[0]).all())
def f5_faces(N, mode='F5'):
    """list of (a, b) for the faces in the family: windows (b = a+3) and blocks with gap >= 5 (mode F5) / end blocks only (Fstar)."""
    out = []
    for a in range(1, N - 1):
        for b in range(a + 3, N - 1):
            g_ = b - a
            if g_ == 3 or (g_ >= 5 and (mode == 'F5' or a == 1 or b == N - 2)): out.append((a, b))
    return out
def cycle_of(g, T):
    edges = [(u, v) for u, v in itertools.combinations(T, 2) if crossing(g, tuple(x for x in T if x not in (u, v)))]
    if not edges: return []
    adj = {}
    for u, v in edges: adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
    assert all(len(x) == 2 for x in adj.values()), 'not a cycle'
    start = min(adj); cyc = [start]; prev = None; cur = start
    while True:
        nxt = [w for w in adj[cur] if w != prev][0] if prev is not None else adj[cur][0]
        if nxt == start: break
        cyc.append(nxt); prev, cur = cur, nxt
    assert len(cyc) == len(edges)
    # facets in cyclic order: edge (cyc[t], cyc[t+1]); facet name = complement 4-set mask
    m = len(cyc); fac = []
    for t in range(m):
        u, v = cyc[t], cyc[(t + 1) % m]
        fac.append(sum(1 << x for x in T if x not in (u, v)))
    return fac
def setup(g, mode='F5'):
    g = np.asarray(g, float); N = len(g)
    pairs = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            Q = (i - 1, i, j - 1, j)
            if crossing(g, Q): pairs[sum(1 << x for x in Q)] = ((i, j), -int(np.sign(np.linalg.det([g[i], g[j - 1], g[j]]))))
    rels = []; meta = []
    for a, b in f5_faces(N, mode):
        T = (a - 1, a, a + 1, b - 1, b, b + 1); cyc = cycle_of(g, T)
        for sub in itertools.combinations(range(len(cyc)), 4):
            rels.append(tuple(cyc[s] for s in sub)); meta.append((a, b))
    return pairs, rels, meta
def phi(g, mode='F5', want_dual=False):
    pairs, rels, meta = setup(g, mode)
    names = sorted(set(pairs) | {F for q in rels for F in q}); idx = {F: t for t, F in enumerate(names)}
    if not names: return (0.0, dict(pairs=pairs, rels=rels, meta=meta, names=names, mu=np.zeros(0), U=0)) if want_dual else 0.0
    c = np.zeros(len(names))
    for F, (_, s) in pairs.items(): c[idx[F]] = -s
    if rels:
        rows, cols, vals = [], [], []
        for r, q in enumerate(rels):
            for p, F in enumerate(q): rows += [2 * r, 2 * r + 1]; cols += [idx[F], idx[F]]; vals += [(-1) ** p, -(-1) ** p]
        M = coo_matrix((vals, (rows, cols)), shape=(2 * len(rels), len(names))).tocsr()
        res = linprog(c, A_ub=M, b_ub=2 * np.ones(2 * len(rels)), bounds=[(-1, 1)] * len(names), method='highs')
    else: res = linprog(c, bounds=[(-1, 1)] * len(names), method='highs')
    assert res.status == 0
    if want_dual: return -res.fun, dict(pairs=pairs, rels=rels, meta=meta, names=names, mu=(-res.ineqlin.marginals if rels else np.zeros(0)), U=len(pairs))
    return -res.fun
def zk(N):
    """P361's Z_k: g_l = (-1)^l (1 - t^2, 2t, 1 + t^2), t = p(l) + 1, p swaps each adjacent pair."""
    p = [l + 1 if l % 2 == 0 else l - 1 for l in range(N)]
    return np.array([[(-1) ** l * x for x in (1 - (p[l] + 1) ** 2, 2 * (p[l] + 1), 1 + (p[l] + 1) ** 2)] for l in range(N)], float)
