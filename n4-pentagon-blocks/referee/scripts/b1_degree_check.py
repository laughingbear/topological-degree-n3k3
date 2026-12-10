#!/usr/bin/env python3
"""Referee check, B1 (i)-(ii): deg on C(V,4) = signed staircase sum at u = -C_0.
Independent methods:
  (A) regular-value count at random u: sum over ALL Gale facets {a,a+1,b,b+1} (cyclic order, edges disjoint) with
      u in the open cone of the four vectors of sign det(C_a,C_{a+1},C_b,C_{b+1}).  Done at 3 random u; must agree.
  (B) linking count: fan surface of Gamma from C_0 (triangles (C_0,C_i,C_{i+1}), i=1..V-2) pierced by ALL arcs
      -C_j -> -C_{j+1}, j = 0..V-1 (mod V), signed; lk(Gamma,-Gamma) = that sum, deg = lk/2.
  (C) staircase sum: cells (i,j), 1<=i, i+2<=j<=V-2; eps = sink sign from the CIRCUIT definition (chi(cell)=g and the four
      in-place replacements by C_0 all = -g); also computed by the PIERCING definition (arc -C_j->-C_{j+1} pierces the
      spherical triangle (C_0,C_i,C_{i+1}) with the crossing sign).  All must agree up to one global sign.
Also checks: no facet through vertex 0 covers u = -C_0; rows i and i+1 never sinks of the same sign in one column.
"""
import numpy as np, sys, itertools, time
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
NMAPS = int(sys.argv[1]) if len(sys.argv) > 1 else 1000

def sgn(x): return 1 if x > 0 else -1

def in_open_cone(M, u):
    """u in open positive cone of the columns of the 4x4 matrix M?  (general position => unique coefficients)"""
    c = np.linalg.solve(M, u)
    return bool((c > 0).all())

def gale_facets(V):
    """all facets {a,a+1,b,b+1} (indices mod V) as ordered 4-tuples (a,a+1,b,b+1) with a < b and edges disjoint"""
    F = []
    for a in range(V):
        for b in range(a + 2, V):
            if a == 0 and b == V - 1: continue       # edges {0,1} and {V-1,0} share vertex 0
            F.append((a, (a + 1) % V, b, (b + 1) % V))
    return F

def deg_regular_value(C, u):
    V = len(C); s = 0
    for (a, a1, b, b1) in gale_facets(V):
        M = np.column_stack([C[a], C[a1], C[b], C[b1]])
        if in_open_cone(M, u): s += sgn(np.linalg.det(M))
    return s

def pierce_sign(C0, Ci, Ci1, J, K):
    """arc -J -> -K pierces spherical triangle (C0,Ci,Ci1)?  point on arc: -(cJ + dK), c,d>0; on triangle: aC0+bCi+eCi1, a,b,e>0.
    i.e. C0 a + Ci b + Ci1 e + J c + K d = 0 with all >0 (up to scale) -- the circuit of the five vectors.
    crossing sign = sign of det(C0,Ci,Ci1, direction of the arc at the crossing) = sign det(C0,Ci,Ci1, -K + ... ) ; we use the
    orientation convention sign det(C0, Ci, Ci1, tangent), tangent of -J -> -K  proportional to (-K) - lam*(-J) direction;
    equivalently sign det(C0,Ci,Ci1,-K) when the crossing point is a positive combination (standard transversality sign)."""
    M = np.column_stack([C0, Ci, Ci1, J, K]); ns = null_space_1(M)
    if ns is None: return 0
    if (np.abs(ns) < 1e-9 * np.abs(ns).max()).any(): return 0     # degenerate circuit (arc shares a vertex with the triangle)
    if (ns > 0).all() or (ns < 0).all():
        return sgn(np.linalg.det(np.column_stack([C0, Ci, Ci1, -K])))
    return 0

def null_space_1(M):
    """the 1-dim kernel of a 4x5 matrix in general position (via cofactors)"""
    v = np.array([(-1) ** m * np.linalg.det(np.delete(M, m, axis=1)) for m in range(5)])
    return v

def sink_sign_circuit(C0, Ci, Ci1, J, K):
    g = sgn(np.linalg.det(np.column_stack([Ci, Ci1, J, K])))
    for rep in range(4):
        cols = [Ci, Ci1, J, K]; cols[rep] = C0
        if sgn(np.linalg.det(np.column_stack(cols))) != -g: return 0
    return g

def staircase(C, method):
    V = len(C); tot = 0; cells = {}
    for i in range(1, V - 3):
        for j in range(i + 2, V - 1):
            e = method(C[0], C[i], C[i + 1], C[j], C[j + 1])
            cells[(i, j)] = e; tot += e
    return tot, cells

def linking_fan(C):
    V = len(C); s = 0
    for i in range(1, V - 1):
        for j in range(V):
            s += pierce_sign(C[0], C[i], C[i + 1], C[j], C[(j + 1) % V])
    return s

t0 = time.time()
summary = {}
for V in range(7, 14):
    agree_A = agree_B = agree_C = agree_u = adj_viol = facet0 = 0; signs = set(); maxabs = 0
    for trial in range(NMAPS):
        C = rng.standard_normal((V, 4))
        us = [rng.standard_normal(4) for _ in range(3)]
        dA = [deg_regular_value(C, u) for u in us]
        if len(set(dA)) == 1: agree_u += 1
        dA = dA[0]
        # at u = -C_0, no facet through 0 may cover
        for (a, a1, b, b1) in gale_facets(V):
            if 0 in (a, a1, b, b1):
                if in_open_cone(np.column_stack([C[a], C[a1], C[b], C[b1]]), -C[0]): facet0 += 1
        dA0 = deg_regular_value(C, -C[0])
        if dA0 == dA: agree_A += 1
        lk = linking_fan(C)
        sC, cellsC = staircase(C, sink_sign_circuit)
        sP, cellsP = staircase(C, pierce_sign)
        if cellsC == cellsP: agree_C += 1
        # the global sign relating deg (method A) to the staircase sum
        if sC != 0: signs.add(dA * sC > 0)
        if abs(sC) == abs(dA) and lk == 2 * sC: agree_B += 1
        maxabs = max(maxabs, abs(sC))
        for (i, j), e in cellsC.items():
            if e != 0 and cellsC.get((i + 1, j), 0) == e: adj_viol += 1
    summary[V] = dict(maps=NMAPS, deg_indep_of_u=agree_u, deg_at_minusC0_eq_deg=agree_A, facets_through_0_covering=facet0,
                      lk_eq_2x_staircase_and_abs_eq=agree_B, circuit_eq_piercing=agree_C, global_signs=sorted(signs),
                      adjacent_same_sign_violations=adj_viol, max_abs_deg_seen=maxabs)
    print(V, summary[V], f'[{time.time()-t0:.0f}s]', flush=True)
