"""Addendum 43: exact checks of the double-wedge identities (Theorems 43.1 and 43.5).

Everything in Python integers / fractions.Fraction (exact). Usage:  python3 -I check_identities.py [path to A42 data folder]

  T1  R^3:  2*lk(A,B) = sum_{i,j} c_ij  (c_ij: signed crossing of edge i of A with the double wedge at vertex j of B)
      and   |lk| <= 1/2 min(floor(L/2) n, L floor(n/2)),  |lk| <= 1/4 #(edge of A, vertex plane of B crossings)
  T2  S^3:  sum_{i,j} c_ij / 2 = lk(A,B) - lk(A,aB)  (lunes), and the same bound
  T3  the published extremal R^3 examples of Addendum 42 (if the data folder is given)
lk itself is computed independently as the signed intersection of B with the fan of A (R^3: triangles A0 Ai Ai+1;
S^3: spherical triangles, an arc meets one iff the 5 Cramer coefficients of the 4 x 5 kernel have the right signs).
"""
import sys, json, random
from fractions import Fraction as F

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def det3(a, b, c): return dot(a, cross(b, c))
def det4(r):
    s = 0
    for k in range(4):
        minor = [[r[i][c] for c in range(4) if c != k] for i in range(1, 4)]
        s += (-1) ** k * r[0][k] * det3(*minor)
    return s
def sg(x): return (x > 0) - (x < 0)

class Degenerate(Exception): pass

# ---------- R^3 ----------
def seg_tri(p, q, a, b, c):
    def o(w, x, y, z): return sg(det3(sub(x, w), sub(y, w), sub(z, w)))
    sp, sq = o(a, b, c, p), o(a, b, c, q)
    if sp == 0 or sq == 0: raise Degenerate
    if sp == sq: return 0
    s1, s2, s3 = o(p, q, a, b), o(p, q, b, c), o(p, q, c, a)
    if 0 in (s1, s2, s3): raise Degenerate
    return sq if s1 == s2 == s3 else 0

def lk_R3(A, B):
    return sum(seg_tri(B[j], B[(j+1) % len(B)], A[0], A[i], A[i+1]) for j in range(len(B)) for i in range(1, len(A)-1))

def wedge_R3(A, B):
    """returns (sum c_ij, number of crossings of edges of A with the vertex planes of B, max_j |column|, max_j crossings_j)"""
    n, L = len(B), len(A); tot = 0; ncross = 0; colmax = 0
    for j in range(n):
        b = B[j]; u = sub(B[j-1], b); v = sub(B[(j+1) % n], b); nr = cross(u, v)
        col = 0
        for i in range(L):
            a0, a1 = A[i], A[(i+1) % L]
            h0, h1 = dot(nr, sub(a0, b)), dot(nr, sub(a1, b))
            if h0 == 0 or h1 == 0: raise Degenerate
            if sg(h0) == sg(h1): continue
            ncross += 1
            lam = F(h0, h0 - h1); x = tuple(F(p) + lam * (q - p) for p, q in zip(a0, a1)); w = tuple(xx - bb for xx, bb in zip(x, b))
            uu, vv, uv = dot(u, u), dot(v, v), dot(u, v); wu, wv = dot(w, u), dot(w, v); D = uu*vv - uv*uv
            s = (wu*vv - wv*uv) / D; t = (wv*uu - wu*uv) / D
            if s == 0 or t == 0: raise Degenerate
            if s * t > 0: col += sg(det3(v, u, sub(a1, a0)))
        tot += col; colmax = max(colmax, abs(col))
    return tot, ncross, colmax

# ---------- S^3 ----------
def kernel(v):  # coefficients r_k of the relation sum r_k v_k = 0 for 5 vectors in R^4
    return [(-1) ** k * det4([v[i] for i in range(5) if i != k]) for k in range(5)]

def arc_tri(p, q, a, b, c):
    for x in (p, q):
        for y in (a, b, c):
            if x == y or x == tuple(-t for t in y): return 0
    r = kernel([p, q, a, b, c])
    if 0 in r: raise Degenerate
    s = [sg(x) for x in r]
    if s[0] == s[1] and s[2] == s[3] == s[4] == -s[0]: return sg(det4([a, b, c, q]))
    return 0

def lk_S3(A, B):
    return sum(arc_tri(B[j], B[(j+1) % len(B)], A[0], A[i], A[i+1]) for j in range(len(B)) for i in range(1, len(A)-1))

def neg(P): return [tuple(-x for x in p) for p in P]

def lune_S3(A, B):
    n, L = len(B), len(A); tot = 0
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
            if r[2] * r[4] > 0: tot += sg(d1)
    return tot

def bound(L, n): return F(min((L // 2) * n, L * (n // 2)), 2)

def main():
    rng = random.Random(2026_12_19)
    # T1
    ok = nz = viol = 0; signs = set()
    for _ in range(3000):
        L, n = rng.randint(3, 9), rng.randint(3, 9)
        A = [tuple(rng.randint(-60, 60) for _ in range(3)) for _ in range(L)]
        B = [tuple(rng.randint(-60, 60) for _ in range(3)) for _ in range(n)]
        try:
            l = lk_R3(A, B); l2 = lk_R3(B, A); w, nc, cm = wedge_R3(A, B)
        except Degenerate:
            continue
        assert l == l2, "lk not symmetric"
        ok += 1; nz += (l != 0)
        if l != 0: signs.add(sg(w) * sg(l))
        assert w == 2 * l, ("identity fails", A, B, l, w)
        assert cm <= L // 2
        if abs(l) > bound(L, n) or 4 * abs(l) > nc: viol += 1
    print(f"T1 R^3: {ok} valid pairs, {nz} with lk != 0; identity 2lk = sum c_ij held in all (global sign {signs}); "
          f"bound/refinement violations {viol}")
    # T2
    ok = nz = viol = 0; signs = set(); same = 0
    for _ in range(1500):
        L, n = rng.randint(3, 8), rng.randint(3, 8)
        A = [tuple(rng.randint(-50, 50) for _ in range(4)) for _ in range(L)]
        B = [tuple(rng.randint(-50, 50) for _ in range(4)) for _ in range(n)]
        try:
            l1 = lk_S3(A, B); l2 = lk_S3(A, neg(B)); w = lune_S3(A, B); l1s = lk_S3(B, A)
        except Degenerate:
            continue
        assert l1 == l1s, "S3 lk not symmetric"
        ok += 1; lam = l1 - l2; nz += (lam != 0); same += (l1 * l2 > 0)
        if lam != 0: signs.add(sg(w) * sg(lam))
        assert w == 2 * lam, ("S3 identity fails", A, B, l1, l2, w)
        if abs(lam) > bound(L, n): viol += 1
    print(f"T2 S^3: {ok} valid pairs, {nz} with lk(A,B) - lk(A,aB) != 0, {same} with lk(A,B), lk(A,aB) of the same strict sign; "
          f"identity held in all (global sign {signs}); Theorem 43.5 violations {viol}")
    # T3
    if len(sys.argv) > 1:
        d = sys.argv[1]
        pf = json.load(open(d + '/pentagon_9gon.json'))
        A = [tuple(map(F, p)) for p in pf['A_pentagon']]; B = [tuple(map(F, p)) for p in pf['B_9gon']]
        den = 1
        for P in A + B:
            for x in P: den = den * x.denominator // __import__('math').gcd(den, x.denominator)
        A = [tuple(int(x * den) for x in p) for p in A]; B = [tuple(int(x * den) for x in p) for p in B]
        l = lk_R3(A, B); w, nc, cm = wedge_R3(A, B)
        print(f"T3 (5,9) example: lk {l}, sum c_ij {w}, crossings {nc} (refinement: 4|lk| <= crossings: {4*abs(l) <= nc}), "
              f"bound {bound(5, 9)}, max column {cm}")
        assert w == 2 * l and abs(l) == bound(5, 9)
        import math
        fam = json.load(open(d + '/pentagon_family.json'))
        def ints(P):
            Q = [tuple(map(F, p)) for p in P]; den = 1
            for p in Q:
                for x in p: den = den * x.denominator // math.gcd(den, x.denominator)
            return [tuple(int(x * den) for x in p) for p in Q], den
        for key in sorted((k for k in fam if k != 'A'), key=int):
            ent = fam[key]
            Araw = fam['A']; Braw = ent['B'] if isinstance(ent, dict) else ent
            Ai, dA = ints(Araw); Bi, dB = ints(Braw)
            D = dA * dB // math.gcd(dA, dB)
            Ai = [tuple(x * (D // dA) for x in p) for p in Ai]; Bi = [tuple(x * (D // dB) for x in p) for p in Bi]
            n = len(Bi); l = lk_R3(Ai, Bi); w, nc, cm = wedge_R3(Ai, Bi)
            assert w == 2 * l
            print(f"T3 pentagon family n={n}: |lk| {abs(l)}, bound {bound(5, n)}, attained {abs(l) == bound(5, n)}, "
                  f"max column {cm}, crossings {nc} = 4|lk|: {nc == 4 * abs(l)}")
    print("ALL CHECKS PASSED")

if __name__ == '__main__':
    main()
