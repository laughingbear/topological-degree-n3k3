"""Addendum 44: exact checks of the self lune identities and of the inequalities behind Theorem 44.5.

Exact integer arithmetic throughout. Reuses the S^3 primitives of Addendum 43 (lk on S^3 via a fan of spherical
triangles and 5-vector Cramer relations). Usage:  python3 -I check_self_lune.py

For a closed geodesic V-gon G (vertices = integer 4-vectors, all 4x4 minors nonzero in practice):
  x  = lk(G, -G)          (= 2 deg on C(V,4), Addendum 4)
  y  = lk(G1, G)          G1 a small perturbation of G
  z  = lk(G1, Gt)         Gt = alternated polygon (p1, -p2, p3, ...) together with its antipode
  wt = lk(Gt1, Gt)        Gt1 a small perturbation of Gt
  Sp, Sm = sum_j I(G1, S_j^+), sum_j I(G1, S_j^-)   (single lunes at the vertices of G)
  a  = 1/2 sum_j #(G1 cap P_j),  b = 1/2 sum_j B_j
Checks:  2x = z - Sm,  2y - z = Sp  (Proposition 44.3);  |2x-2y| <= a, |2x-z| <= a  ((I));
         |x|+|y|+2|z|+|wt|/2 <= V(V-3)/2 + 21V  ((III));  |2z - wt| <= 2b + 28V  ((II));
         and the final bound |x| <= (9/32)V^2 + (67/16)V.
"""
import sys, os, math, random
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'n4-stick-link-quarter', 'code'))
from check_identities import det4, sg, kernel, lk_S3, neg, Degenerate   # Addendum 43 primitives

def lune_parts(A, B):
    n, L = len(B), len(A); sp = sm = 0; ncross = 0
    for j in range(n):
        bm, b0, bp = B[j-1], B[j], B[(j+1) % n]
        for i in range(L):
            a0, a1 = A[i], A[(i+1) % L]
            d0, d1 = det4([bm, b0, bp, a0]), det4([bm, b0, bp, a1])
            if d0 == 0 or d1 == 0: raise Degenerate
            if sg(d0) == sg(d1): continue
            r = kernel([a0, a1, bm, b0, bp])
            if 0 in r: raise Degenerate
            if sg(r[0]) != sg(r[1]): continue
            ncross += 1
            s0 = sg(r[0]); s, t = -r[2] * s0, -r[4] * s0
            if s > 0 and t > 0: sp += sg(d1)
            elif s < 0 and t < 0: sm += sg(d1)
    return sp, sm, ncross

def tilde(G):
    V = len(G)
    alt = [G[k] if k % 2 == 0 else tuple(-x for x in G[k]) for k in range(V)]
    return [alt, neg(alt)] if V % 2 == 0 else [alt + neg(alt)]

def lkm(As, Bs): return sum(lk_S3(a, b) for a in As for b in Bs)

def B_sum(G):
    V = len(G); B = 0
    for j in range(V):
        bm, b0, bp = G[j-1], G[j], G[(j+1) % V]
        for i in range(V):
            if i in ((j-2) % V, (j-1) % V, j, (j+1) % V): continue
            if sg(det4([bm, b0, bp, G[i]])) == sg(det4([bm, b0, bp, G[(i+1) % V]])): B += 1
    return B

def quantities(G, rng, e=4):
    for _ in range(50):
        try:
            G1 = [tuple(x + rng.randint(-e, e) for x in p) for p in G]
            T = tilde(G); T1 = [[tuple(x + rng.randint(-e, e) for x in p) for p in t] for t in T]
            x = lk_S3(G, neg(G)); assert lk_S3(G1, neg(G)) == x
            y = lk_S3(G1, G); z = lkm([G1], T); wt = lkm(T1, T)
            Sp, Sm, nc = lune_parts(G1, G)
            return dict(V=len(G), x=x, y=y, z=z, wt=wt, Sp=Sp, Sm=Sm, a=F(nc, 2), b=F(B_sum(G), 2))
        except Degenerate:
            continue
    return None

def torus(V, S=10**4):
    p, q = (V-1)//2, (V-3)//2
    return [tuple(round(S * f(m * 2 * math.pi * k / V)) for m in (p, q) for f in (math.cos, math.sin)) for k in range(V)]

def check(r):
    V, x, y, z, wt, a, b = r['V'], r['x'], r['y'], r['z'], r['wt'], r['a'], r['b']
    assert 2 * x == z - r['Sm'] and 2 * y - z == r['Sp'], ("self identity fails", r)
    assert abs(2*x - 2*y) <= a and abs(2*x - z) <= a, ("(I) fails", r)
    assert abs(x) + abs(y) + 2*abs(z) + F(abs(wt), 2) <= F(V*(V-3), 2) + 21*V, ("(III) fails", r)
    assert abs(2*z - wt) <= 2*b + 28*V, ("(II) fails", r)
    assert abs(x) <= F(9, 32)*V*V + F(67, 16)*V
    return abs(x) + abs(y) + 2*abs(z) + F(abs(wt), 2) - F(V*(V-3), 2)

def main():
    rng = random.Random(2026_12_19_44)
    print("torus records (perturbed by +-3 on scale 10^4): V, x, y, z, w~, sum B_j, excess of (III)")
    for V in range(7, 22, 2):
        G = [tuple(c + rng.randint(-3, 3) for c in p) for p in torus(V)]
        r = quantities(G, rng)
        ex = check(r)
        m = (V-1)//2
        print(f"  V={V}: x={r['x']} (2C(m,2)={m*(m-1)}), y={r['y']}, z={r['z']}, w~={r['wt']}, sum B_j={int(2*r['b'])}, excess={float(ex)}")
    n = 0; mx = None
    for _ in range(300):
        V = rng.randint(6, 13)
        G = [tuple(rng.randint(-10**4, 10**4) for _ in range(4)) for _ in range(V)]
        r = quantities(G, rng)
        if r is None: continue
        ex = check(r); n += 1; mx = ex if mx is None else max(mx, ex)
    print(f"random polygons V = 6..13: {n} checked; self identities, (I), (II), (III), Theorem 44.5 held in all; max excess of (III) {float(mx)}")
    print("ALL CHECKS PASSED")

if __name__ == '__main__':
    main()
