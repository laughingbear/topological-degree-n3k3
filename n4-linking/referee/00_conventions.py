"""Fixes every sign convention used by the referee, independently of the note's proof.

(1) exact: stereographic projection from e4, phi(x) = (x1,x2,x3)/(1-x4), is orientation preserving from
    S^3 (section 2: (t1,t2,t3) positive at z iff det(z,t1,t2,t3) > 0) to right-handed R^3.
(2) float: the closed-form Gauss routine agrees with the brute-force Gauss integral, and both give +1 on a
    link in R^3 whose Sigma.B is +1 BY INSPECTION (A = square in the xy-plane, counter-clockwise seen from
    +z, Sigma = the flat square with tangent basis (e1,e2), boundary = A by the usual rule; B passes
    through Sigma in the direction +e3: det(e1,e2,e3) = +1).
(3) exact + float: Hopf link on S^3, A through e1 -> e2 -> -e1 -> -e2, B through e3 -> e4 -> -e3 -> -e4.
    By hand with section 2: Sigma = {x4 = 0, x3 >= 0} half great sphere, oriented so that d Sigma = A; its
    tangent basis at e3 is (e1,e2); B passes through e3 with velocity e4; iota = det(e3,e1,e2,e4) = +1.
    So lk(A,B) = +1 in the convention of section 2.  The exact code (literal section 2) and the numerical
    pipeline must both return +1.
"""
import random
from fractions import Fraction
import numpy as np
from lib import det, sgn, lk_exact, cone_chain, fan_chain
import gauss

rng = random.Random(1)

# ---- (1)
print("(1) stereographic projection from e4: sign of det d(phi)(t1,t2,t3) for positive tangent bases, exact")
cnt = 0
for _ in range(200):
    # rational point of S^3 by inverse stereographic projection from -e4
    a = [Fraction(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)]
    q = sum(x * x for x in a)
    z = [2 * x / (1 + q) for x in a] + [(1 - q) / (1 + q)]
    assert sum(x * x for x in z) == 1 and z[3] != 1
    # random tangent vectors: project random rational vectors
    T = []
    for _ in range(3):
        v = [Fraction(rng.randint(-9, 9)) for _ in range(4)]
        c = sum(x * y for x, y in zip(v, z))
        T.append([x - c * y for x, y in zip(v, z)])
    d = det([z] + T)
    if d == 0:
        continue
    if d < 0:
        T[0], T[1] = T[1], T[0]
    assert det([z] + T) > 0
    # d phi (t) = t_{123}/(1-z4) + z_{123} * t4/(1-z4)^2
    J = [[t[k] / (1 - z[3]) + z[k] * t[3] / (1 - z[3]) ** 2 for k in range(3)] for t in T]
    assert det(J) > 0
    cnt += 1
print(f"    {cnt} random rational points / positive tangent bases: image basis right-handed in every case")
f, p = gauss.frame([0, 0, 0, 1])
print("    gauss.frame(e4): det(f1,f2,f3,p) =", round(float(np.linalg.det(np.array([f[0], f[1], f[2], p]))), 12),
      " (general pole = e4 composed with a rotation of determinant +1)")

# ---- (2)
A = np.array([[1, 1, 0], [-1, 1, 0], [-1, -1, 0], [1, -1, 0]], float)             # counter-clockwise seen from +z
B = np.array([[0.1, 0.2, -1], [0.1, 0.2, 1], [5, 0.3, 1], [5, 0.3, -1]], float)   # goes up through the square
def refine(P, k):
    return np.vstack([P[i] + (P[(i + 1) % len(P)] - P[i]) * t for i in range(len(P)) for t in np.arange(k) / k])
print("(2) R^3 link with Sigma.B = +1 by inspection:")
print("    closed form  :", gauss.gauss_polygons(A, B))
print("    midpoint rule:", gauss.gauss_midpoint(refine(A, 400), refine(B, 400)))
print("    reversed B   :", gauss.gauss_polygons(A, B[::-1]), "  swapped:", gauss.gauss_polygons(B, A))

# ---- (3)
e = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
m = lambda v: [-x for x in v]
HA = [e[0], e[1], m(e[0]), m(e[1])]
HB = [e[2], e[3], m(e[2]), m(e[3])]
print("(3) Hopf link on S^3, hand value by section 2: +1")
for apex in ([3, -2, 5, 7], [-1, 4, 2, -3], [2, 3, 1, 1]):
    print("    exact, cone from apex", apex, "->", lk_exact(HA, HB, cone_chain(HA, apex)))
nrng = np.random.default_rng(5)
print("    numerical (value, m, margin) for two poles:", gauss.lk_numeric(HA, HB, nrng))
print("    numerical with B reversed:", [round(v[0], 9) for v in gauss.lk_numeric(HA, HB[::-1], nrng)])
