# B387: all triangles that are lower faces at SOME real theta (Occ over all real theta), exact;
# then the largest family inside Occ (no two sharing two corners) by integer programming (scipy HiGHS).
import sys
from fractions import Fraction as F
from itertools import combinations
import b387_rules as B
import b387_proof as Pf

def occ(build, A):
    P, cyc, M, _, _ = build(A)
    out = {}
    for tri in combinations(cyc, 3):
        lo, hi = None, None; alive = True
        for k in cyc:
            if k in tri: continue
            g0 = Pf.gap(P, tri, k, F(0)); g1 = Pf.gap(P, tri, k, F(1)); b = g1 - g0   # gap = g0 + b*theta > 0
            if b == 0:
                if g0 <= 0: alive = False; break
            elif b > 0:
                t = -g0 / b; lo = t if lo is None or t > lo else lo
            else:
                t = -g0 / b; hi = t if hi is None or t < hi else hi
            if lo is not None and hi is not None and lo >= hi: alive = False; break
        if alive: out[tri] = (lo, hi)
    return P, cyc, M, out

def maxfam(tris):
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    pairs = {}
    for t in tris:
        for e in combinations(t, 2): pairs.setdefault(frozenset(e), len(pairs))
    Amat = lil_matrix((len(pairs), len(tris)))
    for c, t in enumerate(tris):
        for e in combinations(t, 2): Amat[pairs[frozenset(e)], c] = 1
    r = milp(-np.ones(len(tris)), constraints=LinearConstraint(Amat.tocsr(), 0, 1),
             integrality=np.ones(len(tris)), bounds=Bounds(0, 1), options={'time_limit': 60})
    return int(round(-r.fun)), r.status, len(pairs)

if __name__ == '__main__':
    for name, build in (('bottom', B.bottom), ('three', B.three), ('four', B.four)):
        for A in [int(x) for x in sys.argv[1:]]:
            P, cyc, M, O = occ(build, A)
            m = len(cyc)
            memb_in = all(tuple(sorted(t, key=cyc.index)) in O and O[tuple(sorted(t, key=cyc.index))][0] < th < O[tuple(sorted(t, key=cyc.index))][1]
                          if None not in O.get(tuple(sorted(t, key=cyc.index)), (None, None)) else tuple(sorted(t, key=cyc.index)) in O
                          for t, th in M)
            oneZ = [t for t in O if sum(k[0] == 'Z' for k in t) == 1 and len({k[0] for k in t}) == 3]
            best, status, npairs = maxfam(list(O))
            print(f"{name:7s} A={A:3d} m={m:3d} rule={len(M):3d} |Occ|={len(O):4d} (L,R,Z)-triangles in Occ={len(oneZ):4d} "
                  f"pairs={npairs:4d} members in Occ at their times={memb_in}  largest family in Occ={best} (solver status {status})", flush=True)
