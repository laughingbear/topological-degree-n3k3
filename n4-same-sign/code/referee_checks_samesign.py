# Referee checks for topdeg-cyclic-samesign-exact-2026-12-06.md (cold review).
# Run: python3 -I referee_checks.py <dir containing p226_cyclic_colouring.py>
import sys, math, itertools
import numpy as np
sys.path.insert(0, sys.argv[1])
from p226_cyclic_colouring import cyclic_facets, orient, perm_sign

def theorem_c(Vo):
    return np.array([[(-1) ** i * f(math.pi * i / Vo) for f in (math.cos, math.sin, lambda t: math.cos(3*t), lambda t: math.sin(3*t))] for i in range(Vo)])

def sgn(x): return 1 if x > 0 else (-1 if x < 0 else 0)

# ---------- Check 1: steps 1-2 of section 1b at delta = 0 (exact first-order bookkeeping incl. wrap-around) ----------
# Insert C_N = (C_j + C_{j+1})/2 (delta = 0). Every facet of C(V,4) other than the two step-3 facets must have a nonzero
# determinant, and s_G = eps_G * chi(G) must be the SAME constant on all of them (this is exactly what steps 1-2 claim:
# same-sign at zeroth order, with the new labels and the new eps). The two step-3 facets must have determinant exactly 0.
print("Check 1: steps 1-2 at delta=0 (new labels, new eps, all j incl. wrap):")
bad = 0; worst_margin = 1.0
for Vo in range(5, 30, 2):
    C = theorem_c(Vo); V = Vo + 1
    F = cyclic_facets(V); eps = orient(F)
    for j in range(Vo):
        Cn = (C[j] + C[(j + 1) % Vo]) / 2
        C2 = np.vstack([C[:j + 1], Cn[None, :], C[j + 1:]])      # new labels: N = j+1
        N = j + 1
        step3 = {tuple(sorted(((j - 1) % V if j >= 1 else V - 1, j, N, (N + 1) % V))),
                 tuple(sorted((j, N, (N + 1) % V, (N + 2) % V)))}
        signs = set()
        for G in F:
            d = np.linalg.det(C2[list(G)])
            if G in step3:
                if abs(d) > 1e-9: bad += 1; print("  step-3 facet not degenerate", Vo, j, G, d)
                continue
            if abs(d) < 1e-9: bad += 1; print("  zero det on non-step-3 facet", Vo, j, G); continue
            worst_margin = min(worst_margin, abs(d) / 4)   # |C_i| = sqrt(2): det bounded by 4
            signs.add(eps[G] * sgn(d))
        if len(signs) != 1: bad += 1; print("  MIXED signs at delta=0:", Vo, j, signs)
print(f"  violations: {bad}; smallest |det|/4 among non-degenerate facets: {worst_margin:.3e}")

# ---------- Check 2: general position margins of the Theorem C maps (all 4-sets) ----------
print("Check 2: Theorem C general position, min |det| over ALL 4-sets (|C_i|^4 = 4):")
for Vo in range(5, 30, 2):
    C = theorem_c(Vo)
    m = min(abs(np.linalg.det(C[list(T)])) for T in itertools.combinations(range(Vo), 4))
    print(f"  V'={Vo}: min|det| = {m:.3e}", end=";")
print()

# ---------- Check 3: V' = 5 -> V = 6 insertion (not covered by insertion_check.py) and the full degree check ----------
def M4_real(C, F, eps):
    V = len(C); chi = lambda t: sgn(np.linalg.det(C[list(t)]))
    out = set()
    for v in range(V):
        tot = 0
        for G in F:
            if v in G: continue
            cg = chi(G)
            if all(chi(G[:i] + (v,) + G[i+1:]) * cg < 0 for i in range(4)): tot += eps[G] * cg
        out.add(tot)
    return out
print("Check 3: V'=5 insertion, random g, delta=1e-4:")
rng = np.random.default_rng(7); C = theorem_c(5); V = 6; F = cyclic_facets(V); eps = orient(F)
for j in range(5):
    for att in range(200):
        g = rng.standard_normal(4); Cn = (C[j] + C[(j+1) % 5]) / 2 + 1e-4 * g
        C2 = np.vstack([C[:j+1], Cn[None, :], C[j+1:]])
        s = {eps[G] * sgn(np.linalg.det(C2[list(G)])) for G in F}
        if len(s) == 1: break
    print(f"  j={j}: same-sign found after {att+1} tries: {len(s)==1}; M4 at all vertices = {M4_real(C2, F, eps)} (D(6)=1)")

# ---------- Check 4: eps on the staircase at v=0 (geometric reading) and rows>=3 vs C(V-2,4) (induction remark) ----------
print("Check 4: eps constant on the D_0 staircase? and eps_V(rows>=3) vs eps_{V-2} relabelled:")
for V in range(7, 16):
    F = cyclic_facets(V); eps = orient(F)
    st = {eps[G] for G in F if 0 not in G}
    # rows >= 3: facets avoiding 0,1,2.  C(V-2,4) on labels 0,3,...,V-1 ; relabel 0->0, k->k-2.
    F2 = cyclic_facets(V - 2); eps2 = orient(F2)
    ratios = set()
    for G in F:
        if any(x in G for x in (0, 1, 2)): continue
        G2 = tuple(x - 2 for x in G); assert G2 in eps2
        ratios.add(eps[G] * eps2[G2])
    print(f"  V={V}: eps values on staircase {sorted(st)}; eps_V/eps_(V-2) on rows>=3: {sorted(ratios)}")

# ---------- Check 5: rotation i -> i+1 is an orientation-preserving automorphism (lam = +1), used for the wrap case ----------
print("Check 5: eps(rot G) * eps(G) * perm_sign(rot G) constant = ?")
for V in range(6, 16):
    F = cyclic_facets(V); eps = orient(F)
    def rot(G):
        t = tuple((x + 1) % V for x in G); return tuple(sorted(t)), perm_sign(t)
    lams = {eps[rot(G)[0]] * eps[G] * rot(G)[1] for G in F}
    print(f"  V={V}: {lams}", end=";")
print()
