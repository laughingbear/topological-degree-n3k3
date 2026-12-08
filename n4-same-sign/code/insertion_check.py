# Even-V same-sign insertion check (samesign doc, section 1b), 2026-12-06.
# Needs numpy and p226_cyclic_colouring.py in the same folder. Run: python insertion_check.py  (about 1-3 min)
# For every odd Vo = 7..29 and every j, inserts C_N = (C_j + C_{j+1})/2 + 1e-5 g between j and j+1 in the Theorem C map,
# draws random g until all facet signs agree (the proof says an open cone of g works), and checks M_4(v) = D(Vo+1) at all v.
# Determinants: exact integers of round(10^15 C) (rounding caveat).
import sys, math, itertools
import numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p226_cyclic_colouring import cyclic_facets, orient, perm_sign
from fractions import Fraction

def det4(a):
    def d3(m): return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
    return sum((-1)**c * a[0][c] * d3([[a[r][k] for k in range(4) if k != c] for r in range(1, 4)]) for c in range(4))

def theorem_c(Vo):
    return [[(-1) ** i * f(math.pi * i / Vo) for f in (math.cos, math.sin, lambda t: math.cos(3*t), lambda t: math.sin(3*t))] for i in range(Vo)]

def evaluate(C, scale=10**15):
    V = len(C); Ci = [[round(scale * x) for x in c] for c in C]
    F = cyclic_facets(V); eps = orient(F); cache = {}
    def chi(t):
        k = tuple(sorted(t))
        if k not in cache: cache[k] = det4([Ci[x] for x in k])
        assert cache[k] != 0
        return (1 if cache[k] > 0 else -1) * perm_sign(t)
    s = [eps[G] * chi(G) for G in F]
    if len(set(s)) != 1: return False, None
    M4 = set()
    for v in range(V):
        tot = 0
        for G in F:
            if v in G: continue
            cg = chi(G)
            if all(chi(G[:i] + (v,) + G[i+1:]) * cg < 0 for i in range(4)): tot += eps[G] * cg
        M4.add(tot)
    return True, M4

rng = np.random.default_rng(0)
bad = 0; total = 0
for Vo in range(7, 30, 2):
    C = theorem_c(Vo); V = Vo + 1; D = (V - 2) * (V - 4) // 8
    for j in range(Vo):
        # new labels: 0..j old, j+1 = N, j+2.. = old j+1..
        Cj, Cj1 = np.array(C[j]), np.array(C[(j + 1) % Vo]); Cjm1 = np.array(C[(j - 1) % Vo]); Cj2 = np.array(C[(j + 2) % Vo])
        mid = (Cj + Cj1) / 2
        # try random g until the inserted map is same-sign (proof says an open cone works; find it by the two sign tests)
        ok = False
        for attempt in range(40):
            g = rng.standard_normal(4); g /= np.linalg.norm(g)
            Cn = list(mid + 1e-5 * g)
            C2 = C[:j + 1] + [Cn] + C[j + 1:]
            same, M4 = evaluate(C2)
            if same: ok = True; break
        total += 1
        if not ok or M4 != {D}: bad += 1; print("FAIL", Vo, j, ok, M4)
print(f"insertions tested: {total}; failures (no same-sign g found in 40 random tries, or degree != D(V)): {bad}")

