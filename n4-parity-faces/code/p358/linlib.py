"""P358: LP relaxation Phi_lin of Phi_face (alternating inequalities on the cycles of facets around faces with 2k-4 vertices)."""
import sys, os, itertools, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p356'))
from fliplib import Setting, bits
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def alt_rows(A, sizes=(4, 6), honly=False):
    """list of (facet indices in cyclic order) for every cyclically ordered even subset of every cycle."""
    fl = A['facets']; hset = set(t for t, F in enumerate(fl) if F in A['iota'])
    out = []
    for c in A['cycles']:
        m = len(c)
        for r in sizes:
            if r > m: continue
            for sub in itertools.combinations(range(m), r):
                q = tuple(c[s] for s in sub)
                if honly and not all(x in hset for x in q): continue
                out.append(q)
    return out

def phi_lin(A, sizes=(4, 6), honly=False, want_dual=False):
    fl = A['facets']; f = len(fl); idx = {F: t for t, F in enumerate(fl)}
    if A['U'] == 0: return (0, None, None) if want_dual else 0
    Q = alt_rows(A, sizes, honly)
    c = np.zeros(f)
    for F, s in A['iota'].items(): c[idx[F]] = -s
    rows, cols, vals = [], [], []
    for r, q in enumerate(Q):
        for p, t in enumerate(q):
            rows += [2 * r, 2 * r + 1]; cols += [t, t]; vals += [(-1) ** p, -(-1) ** p]
    if Q:
        M = coo_matrix((vals, (rows, cols)), shape=(2 * len(Q), f)).tocsr()
        res = linprog(c, A_ub=M, b_ub=2 * np.ones(2 * len(Q)), bounds=[(-1, 1)] * f, method='highs')
    else:
        res = linprog(c, bounds=[(-1, 1)] * f, method='highs')
    assert res.status == 0, res.message
    if want_dual:
        mu = -res.ineqlin.marginals if Q else np.zeros(0)
        return -res.fun, Q, mu
    return -res.fun
