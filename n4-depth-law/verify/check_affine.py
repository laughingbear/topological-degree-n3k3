"""Exact checks for the affine picture (h2-proof.md, section 2) and the inputs it uses.

1. Proposition A.  Points P_k in Z^3; C_k = (P_k, 1) for k != x, y and C_x = -(X, 1), C_y = -(Y, 1) (a half-space pair).
   omega_v(Z) := signed number of slot edges (j, j+1), j = v+2..v-3, crossing the open wedge
   W_v = {P_v - s(P_{v-1} - P_v) - t(P_{v+1} - P_v) : s, t > 0}, + when crossing from n_v < 0 to n_v > 0,
   n_v = (P_{v-1} - P_v) x (P_{v+1} - P_v).  Claims: w_y(C) = omega_y(Z with X -> 2Y - X), w_y(C^(x)) = omega_y(Z),
   and the same with x, y exchanged; deg C = w_x + w_y - w_xy (half-space formula).
2. Lemma W: |w_v| <= b on random maps.
3. Half-space formula for random half-space sets of size 1..4 (points lifted, U negated): deg C = S(U).
All in exact integer / rational arithmetic.  Output: ../logs/check_affine.txt
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import random, collections
from fractions import Fraction
from exact import Map, lift_points

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

def omega(P, v):
    V = len(P); Pv = P[v]; A = sub(P[(v - 1) % V], Pv); B = sub(P[(v + 1) % V], Pv); n = cross(A, B)
    AB = dot(cross(A, B), n); tot = 0
    for i in range(2, V - 2):
        j = (v + i) % V; p, q = sub(P[j], Pv), sub(P[(j + 1) % V], Pv)
        a, b = dot(n, p), dot(n, q)
        if a == 0 or b == 0:
            raise ValueError("degenerate")
        if (a < 0) == (b < 0):
            continue
        lam = Fraction(a, a - b); z = tuple(Fraction(pp) + lam * (qq - pp) for pp, qq in zip(p, q))
        s = Fraction(dot(cross(z, B), n)) / AB; t = Fraction(dot(cross(A, z), n)) / AB
        if s < 0 and t < 0:
            tot += 1 if a < 0 else -1
    return tot

rng = random.Random(20261130)
stats = collections.Counter(); bad = collections.Counter()
for trial in range(3000):
    V = rng.randint(6, 12)
    P = [tuple(rng.randint(-40, 40) for _ in range(3)) for _ in range(V)]
    x = 0; y = rng.randint(1, V // 2); dist = y
    try:
        M = Map(lift_points(P, {x, y}))
        Mx = M.negate({x}); My = M.negate({y})
        Px = list(P); Px[x] = tuple(2 * a - b for a, b in zip(P[y], P[x]))       # X -> X* = 2Y - X
        Py = list(P); Py[y] = tuple(2 * a - b for a, b in zip(P[x], P[y]))       # Y -> Y* = 2X - Y
        o = (omega(Px, y), omega(P, y), omega(Py, x), omega(P, x))
    except ValueError:
        stats['skipped (degenerate)'] += 1; continue
    w = (M.w({y}, rng), Mx.w({y}, rng), M.w({x}, rng), My.w({x}, rng))
    key = f"distance {dist if dist > 1 else '1 (adjacent)'}"
    stats[key] += 1
    if w != o: bad[key] += 1
    d = M.deg(rng)
    if d != w[0] + w[2] - M.w({x, y}, rng): bad['half-space formula, pairs'] += 1
    if any(abs(t) > (V - 3) // 2 for t in w): bad['Lemma W'] += 1
    # half-space formula for a random half-space set of size 1..4 (point lift: any subset is a half-space set)
    U = set(rng.sample(range(V), rng.randint(1, 4)))
    try:
        MU = Map(lift_points(P, U))
        if MU.deg(rng) != MU.S(U, rng): bad['half-space formula, |U| <= 4'] += 1
        stats['half-space sets tested'] += 1
    except ValueError:
        pass
print("Proposition A: w_y(C) = omega_y(Z^{X*}), w_y(C^(x)) = omega_y(Z), w_x(C) = omega_x(Z^{Y*}), w_x(C^(y)) = omega_x(Z)")
for k in sorted(stats): print(f"  {k}: {stats[k]} configurations")
print("failures:", dict(bad) if bad else "none")
