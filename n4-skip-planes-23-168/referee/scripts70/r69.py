"""Batch 69 referee: extra quantities (octant triangles, skip polygon, U/Q alternation). Exact integers."""
import math, random
from core import *
from selfq import *

def altQ(P): return [p if k % 2 == 0 else neg(p) for k, p in enumerate(P)]
def X(P): return lk_fan(poly_edges(P), poly_edges([neg(p) for p in P]))
def skip_edges(P):
    V = len(P); return [(P[j-1], P[(j+1) % V]) for j in range(V)]

def octants(P, A):
    """for each j: crossings of 1-chain A with P_j, classified by sign pattern (s_{j-1}, s_j, s_{j+1}) of the coefficients
    of the crossing point in basis (p_{j-1},p_j,p_{j+1}); orientation sign det(p_{j-1},p_j,p_{j+1},a1) (P_j orientation).
    returns list over j of dict pattern -> [signed, count]"""
    V = len(P); out = []
    for j in range(V):
        bm, b0, bp = P[j-1], P[j], P[(j+1) % V]
        D = {}
        for (a0, a1) in A:
            d0, d1 = det4(bm, b0, bp, a0), det4(bm, b0, bp, a1)
            if d0 == 0 or d1 == 0: raise Degenerate
            if sg(d0) == sg(d1): continue
            r = ker5([a0, a1, bm, b0, bp])
            if 0 in r: raise Degenerate
            s0 = sg(r[0])
            pat = (-sg(r[2]) * s0, -sg(r[3]) * s0, -sg(r[4]) * s0)
            e = D.setdefault(pat, [0, 0]); e[0] += sg(d1); e[1] += 1
        out.append(D)
    return out

def tot(oc, pats):
    s = c = 0; sabs = 0
    for D in oc:
        sj = 0
        for p in pats:
            if p in D: s += D[p][0]; c += D[p][1]; sj += D[p][0]
        sabs += abs(sj)
    return s, sabs, c

PP = [(1,1,1),(1,-1,1)]      # S+  = Delta  u (-Delta')
SPm = [(-1,-1,-1),(-1,1,-1)] # S-  = -Delta u Delta'
TT = [(1,1,-1),(1,-1,-1)]    # side lune lambda>0, nu<0
TTp = [(-1,1,1),(-1,-1,1)]   # side lune lambda<0, nu>0

def full(P, rng, M=10**12, r=1000, types=False):
    V = len(P)
    G = poly_edges(P); aG = poly_edges([neg(p) for p in P]); Gt = tilde_edges(P)
    G1 = poly_edges(perturb(P, rng, M, r)); Gt1 = tilde_vertices_perturbed(P, rng, M, r)
    R = {}
    R['x'] = lk_fan(G, aG); R['y'] = lk_fan(G1, G); R['z'] = lk_fan(G1, Gt); R['wt'] = lk_fan(Gt1, Gt)
    R['xx'] = lk_fan(G1, aG)
    sk = skip_edges(P); ask = [(neg(u), neg(v)) for (u, v) in sk]
    R['y2'] = lk_fan(G1, sk); R['x2'] = lk_fan(G1, ask)
    oc = octants(P, G1); R['oc'] = oc
    R['Sp'] = tot(oc, PP)[0]; R['Sm'] = tot(oc, SPm)[0]; R['T'] = tot(oc, TT)[0]; R['Tp'] = tot(oc, TTp)[0]
    R['D'] = tot(oc, [(1,1,1)]); R['mDp'] = tot(oc, [(1,-1,1)]); R['mD'] = tot(oc, [(-1,-1,-1)]); R['Dp'] = tot(oc, [(-1,1,-1)])
    R['ncr'] = sum(sum(v[1] for v in D.values()) for D in oc)
    R['a'] = R['ncr'] / 2
    A, B = AB_counts(P); R['A'] = A; R['B'] = B; R['b'] = sum(B) / 2; R['sA'] = sum(A)
    if types:
        c = rand_vec(rng, 10**9); T, cnt = type_count(P, c); R['types'] = T
        eps = 0
        for i in range(V):
            for j in range(i+2, V):
                if (j+1) % V == i: continue
                eps += sg(det4(P[i], P[(i+1) % V], P[j], P[(j+1) % V]))
        R['eps'] = eps
    return R

S = 10**6
def screw(V, al, be, rng, S=S, jit=50):
    return [tuple(int(round(S*f)) + rng.randint(-jit, jit) for f in (math.cos(al*t), math.sin(al*t), math.cos(be*t), math.sin(be*t)))
            for t in [2*math.pi*k/V for k in range(V)]]
def rec(V, rng): return screw(V, (V-1)//2, (V-3)//2, rng)
def randP(V, rng): return [rand_vec(rng, S) for _ in range(V)]

def hemisphere(P):
    """exact-ish: find integer l with l.p>0 for all p via LP (scipy) then verify exactly; returns l or None"""
    import numpy as np
    from scipy.optimize import linprog
    A = np.array(P, dtype=float); A = A / np.linalg.norm(A, axis=1)[:, None]
    # maximise t s.t. A l >= t, -1<=l<=1
    res = linprog(c=[0,0,0,0,-1], A_ub=np.hstack([-A, np.ones((len(P),1))]), b_ub=np.zeros(len(P)),
                  bounds=[(-1,1)]*4+[(None,1)], method='highs')
    if res.status != 0 or res.x[4] <= 1e-12: return None, (res.x[4] if res.status == 0 else None)
    l = tuple(int(round(v * 10**9)) for v in res.x[:4])
    ok = all(sum(a*b for a, b in zip(l, p)) > 0 for p in P)
    return (l if ok else None), res.x[4]
