"""Batch 70 referee: Lemma S (skip splitting), budget lemma, Theorem E quantities. Exact integers.
Conventions (as core.lk_fan): lk(A,B) = I(B, cone over A), sign det(tri, q1); I(X, T) for triangle T = sum arc_meets_tri."""
import math, random, json
from core import *
from selfq import *
from r69 import full, X, skip_edges, rec, randP, screw, hemisphere, altQ, S

def edges_of(P): return poly_edges(P)
def aedges(E): return [(neg(u), neg(v)) for (u, v) in E]
def I_tri(E, T):
    a, b, c = T
    return sum(arc_meets_tri(q0, q1, a, b, c) for (q0, q1) in E)
def tri(P, j):
    V = len(P); return (P[j-1], P[j], P[(j+1) % V])
def ntri(P, j): return tuple(neg(t) for t in tri(P, j))

def halves(P):
    V = len(P); assert V % 2 == 0
    ev = [P[k] for k in range(0, V, 2)]; od = [P[k] for k in range(1, V, 2)]
    return ev, od

def skip_poly(P):
    """V odd: the single V-gon (p_0, p_2, ..., p_{V-1}, p_1, p_3, ...), whose edges are exactly the f_j = [p_{j-1},p_{j+1}]"""
    V = len(P); return [P[(2*k) % V] for k in range(V)]

def plane_sign(P, j, v):
    bm, b0, bp = tri(P, j); return sg(det4(bm, b0, bp, v))

def crossings(P, j, E):
    """number of transversal crossings of edges E with P_j (both endpoint signs nonzero and opposite)"""
    n = 0
    for (u, v) in E:
        s1, s2 = plane_sign(P, j, u), plane_sign(P, j, v)
        if s1 and s2 and s1 != s2: n += 1
        elif (s1 == 0) != (s2 == 0): pass   # touch at an endpoint on P_j
    return n

def lemmaS(P):
    """returns dict with all Lemma S quantities (raises Degenerate)"""
    V = len(P); G = edges_of(P); aG = aedges(G)
    sk = skip_edges(P)            # f_j = [p_{j-1}, p_{j+1}]
    R = {'V': V}
    R['x'] = lk_fan(G, aG)
    R['x2'] = lk_fan(G, aedges(sk))           # lk(Gamma, -Gamma^(2)), clean (disjoint)
    R['x2_rev'] = lk_fan(aedges(sk), G)       # symmetry check
    A, B = AB_counts(P); R['A'] = A; R['B'] = B; R['a0'] = sum(A) / 2; R['b'] = sum(B) / 2
    mn = [min(x, y) for x, y in zip(A, B)]; R['halfsummin'] = sum(mn) / 2
    if V % 2 == 0:
        ev, od = halves(P); Ee, Eo = edges_of(ev), edges_of(od)
        # check: Sigma_{j odd} f_j = Gamma_ev edges
        assert sorted(sk[j] for j in range(1, V, 2)) == sorted(Ee)
        R['xev'] = lk_fan(Ee, aedges(Ee)); R['xod'] = lk_fan(Eo, aedges(Eo))
        R['lk_ev_aod'] = lk_fan(Ee, aedges(Eo)); R['lk_od_aev'] = lk_fan(Eo, aedges(Ee))
        mpar = [I_tri(Ee if j % 2 else Eo, ntri(P, j)) for j in range(V)]
        mx = [I_tri(Eo if j % 2 else Ee, ntri(P, j)) for j in range(V)]
        R['mpar'] = sum(mpar); R['mx'] = sum(mx)
        R['sigma'] = R['xev'] + R['xod']; R['tau'] = 2 * R['lk_ev_aod']
        R['S1'] = R['x2'] - (R['sigma'] + R['mpar'])
        R['S2'] = R['x2'] - (R['tau'] + R['mx'])
        # budget lemma per j: transversal crossings of each half with P_j, and per-j |I| bounds
        bud = 0; alt = 0
        for j in range(V):
            ce, co = crossings(P, j, Ee), crossings(P, j, Eo)
            bud = max(bud, ce - mn[j], co - mn[j])
            # |I(H, -Delta_j)| <= ceil(N/2) and <= mn/2 + 1/2, both halves
            for m_, c_ in ((mpar[j], ce if j % 2 else co), (mx[j], co if j % 2 else ce)):
                alt = max(alt, abs(m_) - (mn[j] + 1) / 2, abs(m_) - (c_ + 1) // 2)
        R['budget_excess'] = bud; R['alt_excess'] = alt
        R['mpar_excess'] = abs(R['mpar']) - (R['halfsummin'] + V / 2)
        R['mx_excess'] = abs(R['mx']) - (R['halfsummin'] + V / 2)
        R['hemi_ev'] = hemisphere(ev)[0] is not None; R['hemi_od'] = hemisphere(od)[0] is not None
    else:
        Q2 = skip_poly(P); E2 = edges_of(Q2)
        assert sorted(E2) == sorted(sk)
        R['x_G2'] = lk_fan(E2, aedges(E2))
        mj = [I_tri(E2, ntri(P, j)) for j in range(V)]
        R['msum'] = sum(mj); R['sigma'] = R['x_G2'] / 2
        R['S3'] = 2 * R['x2'] - (R['x_G2'] + R['msum'])
        bud = 0; alt = 0
        for j in range(V):
            c2 = crossings(P, j, E2)
            bud = max(bud, c2 - 2 * mn[j])
            alt = max(alt, abs(mj[j]) - (mn[j] + 1), abs(mj[j]) - (c2 / 2 + 1))
        R['budget_excess'] = bud; R['alt_excess'] = alt
        R['S3_bound_excess'] = abs(R['x2'] - R['x_G2'] / 2) - (R['halfsummin'] + V / 2)
    return R
