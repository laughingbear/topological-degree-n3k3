"""P358: local-projection LP Phi_loc.  Variables: eta_F for H-facets only.  For every cycle whose 6-set T has an allowed run-shape, the vector
(eta_F : F H-facet in the cycle) must lie in the convex hull of the projections of the two-arc colourings of the cycle (non-H facets free, NOT shared between cycles)."""
import sys, os, itertools, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
from linlib import *
def shape(Tc):
    runs = []; cur = 1
    for a, b in zip(Tc, Tc[1:]):
        if b == a + 1: cur += 1
        else: runs.append(cur); cur = 1
    runs.append(cur); return tuple(sorted(runs, reverse=True))
def two_arc(m):
    pats = {tuple([1] * m), tuple([-1] * m)}
    for a in range(m):
        for L in range(1, m):
            p = [-1] * m
            for t in range(L): p[(a + t) % m] = 1
            pats.add(tuple(p))
    return sorted(pats)
TA = {m: two_arc(m) for m in range(3, 7)}
def phi_loc(S, A, fam=None, want=False):
    fl = A['facets']; N = S.N; hl = sorted(A['iota']); hidx = {F: t for t, F in enumerate(hl)}; U = len(hl)
    if U == 0: return 0
    blocks = []
    for c in A['cycles']:
        E = fl[c[0]]
        for t in c: E &= fl[t]
        Tc = [v for v in range(N) if not E >> v & 1]
        if fam is not None and shape(Tc) not in fam: continue
        hp = [(p, hidx[fl[t]]) for p, t in enumerate(c) if fl[t] in hidx]
        if len(hp) < 2: continue
        proj = sorted(set(tuple(pt[p] for p, _ in hp) for pt in TA[len(c)]))
        if len(proj) == 2 ** len(hp): continue
        blocks.append(([h for _, h in hp], proj, Tc))
    nl = sum(len(b[1]) for b in blocks); nv = U + nl
    cobj = np.zeros(nv); 
    for F, s in A['iota'].items(): cobj[hidx[F]] = -s
    rows, cols, vals, beq = [], [], [], []; r = 0; off = U
    for hs, proj, _ in blocks:
        for q, h in enumerate(hs):              # eta_h - sum lam p_q = 0
            rows.append(r); cols.append(h); vals.append(1.0)
            for j, p in enumerate(proj): rows.append(r); cols.append(off + j); vals.append(-p[q])
            beq.append(0.0); r += 1
        for j in range(len(proj)): rows.append(r); cols.append(off + j); vals.append(1.0)
        beq.append(1.0); r += 1; off += len(proj)
    bounds = [(-1, 1)] * U + [(0, None)] * nl
    if r:
        M = coo_matrix((vals, (rows, cols)), shape=(r, nv)).tocsr()
        res = linprog(cobj, A_eq=M, b_eq=beq, bounds=bounds, method='highs')
    else: res = linprog(cobj, bounds=bounds, method='highs')
    assert res.status == 0, res.message
    return (-res.fun, blocks, res) if want else -res.fun
