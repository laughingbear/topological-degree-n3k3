"""A1: incidence counts of C(V,4) at V=5,6,7,9 (+ consistency checks).  B1: one-sphere identity on >=200 maps x 20 dirs.
B2: invariance of facet signs under h -> eps h.  Usage: python3 -I check_A1_B1.py"""
import sys, itertools, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *

print("=== A1: incidence counts ===")
for V in (5, 6, 7, 9, 11):
    F = facets(V)
    edges = {}
    for t in F:
        for e in itertools.combinations(sorted(t), 2):
            edges.setdefault(e, 0); edges[e] += 1
    def cdist(a, b): d = (b - a) % V; return min(d, V - d)
    poly = [edges[e] for e in edges if cdist(*e) == 1]
    cross2 = [edges[e] for e in edges if cdist(*e) == 2]
    cross3 = [edges[e] for e in edges if cdist(*e) >= 3]
    # consecutive-four facets and their edge types
    cons = [t for t in F if cdist(t[1], t[2]) == 1]
    def ntype(t):
        es = list(itertools.combinations(t, 2)); return sum(cdist(*e) == 1 for e in es), sum(cdist(*e) >= 2 for e in es)
    print(f"V={V}: F={len(F)} (V(V-3)/2={V*(V-3)//2}); polygon edge in {sorted(set(poly))} facets (claim V-2={V-2}); "
          f"dist-2 cross edge in {sorted(set(cross2))} (claim 3); dist>=3 in {sorted(set(cross3)) or '-'} (claim 4); "
          f"#consecutive-four facets {len(cons)} (claim V), their (poly,cross) edge counts {sorted(set(ntype(t) for t in cons))} (claim (3,3)); "
          f"other facets {sorted(set(ntype(t) for t in F if t not in cons))} (claim (2,4)); all edges of K_V present: {len(edges)==V*(V-1)//2}")
    # double count: sum over edges of incidence = 6F
    assert sum(edges.values()) == 6 * len(F)
    # the earlier (16:25) bound refuted at q=0 by D(V): check numbers
    b = (V - 3) // 2; D = b * (b + 1) // 2
    print(f"   D(V)={D}; old bound (V^2-4V)/8={(V*V-4*V)/8:.3f}; corrected V(V-3)/8={V*(V-3)/8:.3f}; slack corrected-D = {V*(V-3)/8-D:.3f} (claim (V-3)/2={(V-3)/2} for odd V)")

print("\n=== B1/B2: one-sphere identity 2deg = sum_{t in W_n} s_t; invariance under h->eps h ===")
rng = np.random.default_rng(7); bad = 0; tot = 0; maxV = 0
for m in range(220):
    V = int(rng.integers(6, 14)); C = unit(rng.standard_normal((V, 4)))
    s = signs(C); d = degree(C, rng=rng)
    for k in range(20):
        n = rng.standard_normal(4); n /= np.linalg.norm(n)
        W = W_direct(C, n); lhs = 2 * d; rhs = int(s[W].sum()); tot += 1
        if lhs != rhs: bad += 1
    # B2: scale h along n by eps
    n = rng.standard_normal(4); n /= np.linalg.norm(n); h = C @ n; p = C - np.outer(h, n)
    for eps in (0.01, 0.3, 7.0):
        C2 = unit(p + eps * np.outer(h, n))
        assert (signs(C2) == s).all() and degree(C2, rng=rng) == d, "B2 fails"
print(f"identity checked on {tot} (map, direction) pairs, failures: {bad}; B2 (eps=0.01,0.3,7) held on all maps")

# the crossing-sign rule: t in W_n <=> projected quadruple has a positive dependence (origin in conv hull of p_t)
print("\n=== B1 geometric reading: t in W_n <=> projected points p_t have a positive linear dependence ===")
bad = 0; tot = 0
for m in range(100):
    V = 9; C = unit(rng.standard_normal((V, 4))); n = rng.standard_normal(4); n /= np.linalg.norm(n)
    P = C - np.outer(C @ n, n)        # projections to n^perp (as vectors in R^4 orthogonal to n)
    W = W_direct(C, n)
    for k, t in enumerate(facets(V)):
        M = P[list(t)]                 # 4 x 4 of rank 3; dependence = null vector
        _, sv, Vt = np.linalg.svd(M.T); lam = Vt[-1]
        posdep = (lam > 0).all() or (lam < 0).all(); tot += 1
        if posdep != W[k]: bad += 1
print(f"checked {tot} facets: mismatches {bad}")
