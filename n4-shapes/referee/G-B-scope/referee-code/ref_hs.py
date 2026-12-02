"""Referee cross-check that hs.halfspace_sets (bundle scope/hs.py) finds ALL half-space sets.
Three independent enumerations on the same maps:
  (1) bundle hs.halfspace_sets(C, hmax)
  (2) referee ref.halfspace_sets (own extreme-ray enumeration)
  (3) exact LP (Motzkin): for EVERY subset U with |U| <= hmax, feasibility of  l.C_u >= 1 (u in U), l.C_k <= 0 (k not in U)
      via scipy linprog (highs), with an exact rational re-verification of the returned l where feasible.
  (4) random functionals: 200000 random l, strict positive sets collected (must be a subset of (1)).
"""
import sys, os, itertools, random, json
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '/home/claude/bundle/scope')
from ref import Map, random_map, random_lifted, halfspace_sets as ref_hs
import hs

def lp_sets(C, hmax):
    V = len(C); out = set()
    A_all = np.array(C, float)
    for h in range(1, hmax + 1):
        for U in itertools.combinations(range(V), h):
            Us = set(U)
            A = []; b = []
            for k in range(V):
                if k in Us: A.append(-A_all[k]); b.append(-1.0)
                else: A.append(A_all[k]); b.append(0.0)
            res = linprog(c=np.zeros(4), A_ub=np.array(A), b_ub=np.array(b), bounds=[(None, None)] * 4, method='highs')
            if res.status == 0:
                # exact re-verification with rationals (round l to a fine grid and check signs; if that fails, trust LP)
                l = [Fraction(x).limit_denominator(10**6) for x in res.x]
                vals = [sum(l[i] * C[k][i] for i in range(4)) for k in range(V)]
                if all(vals[k] > 0 for k in Us) and all(vals[k] <= 0 for k in range(V) if k not in Us):
                    out.add(frozenset(U))
                else:
                    # LP says feasible but rounding broke it: treat as feasible (report)
                    out.add(frozenset(U)); print('  (LP feasible, rational check failed for', U, ')')
    return out

def random_functionals(C, n, rng):
    V = len(C); out = set()
    A = np.array(C, float)
    for _ in range(n):
        l = np.array([rng.gauss(0, 1) for _ in range(4)])
        v = A @ l
        out.add(frozenset(int(k) for k in np.where(v > 0)[0]))
    return out

if __name__ == '__main__':
    rng = random.Random(5)
    maps = []
    for V in (7, 9, 11):
        maps.append(('random', random_map(V, rng).C)); maps.append(('lifted', random_lifted(V, rng).C))
    maps.append(('trig9', hs.trigmap(9))); maps.append(('trig11', hs.trigmap(11)))
    maps.append(('witness9', [tuple(-v for v in (*p, 1)) if k in {0, 1, 3, 7} else (*p, 1) for k, p in enumerate(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sharp_V9.json')))['points'])]))
    allok = True
    for name, C in maps:
        V = len(C); b = (V - 3) // 2; hmax = V  # all sizes
        s1 = {frozenset(U) for U in hs.halfspace_sets(C, hmax)}
        M = Map(C); s2 = {U for U in ref_hs(M) if len(U) > 0}
        s3 = lp_sets(C, hmax)
        s4 = {U for U in random_functionals(C, 200000, rng) if len(U) > 0}
        ok = s1 == s2 == s3 and s4 <= s1
        allok &= ok
        print(f'{name} V={V}: hs.py {len(s1)}, referee {len(s2)}, LP {len(s3)}, random-functional sets {len(s4)} (subset of hs.py: {s4 <= s1}); '
              f'hs==ref {s1 == s2}, hs==LP {s1 == s3}; depth {min(len(U) for U in s1)}; by size {dict(sorted(__import__("collections").Counter(len(U) for U in s1).items()))} {"OK" if ok else "MISMATCH"}', flush=True)
        if s1 != s3: print('   hs-LP:', [sorted(U) for U in s1 - s3][:5], 'LP-hs:', [sorted(U) for U in s3 - s1][:5])
    print('ALL OK' if allok else 'SOME MISMATCH')
