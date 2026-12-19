#!/usr/bin/env python3
"""Exact checks of the example polygons of this addendum (rational arithmetic only).

For every pair (A, B) in ../data/quadrilateral_examples.json, ../data/pentagon_family.json and ../data/pentagon_9gon.json it computes
  * the linking number by crossing count in 3 random integer projections (A-over and B-over sums, all six must agree);
  * that A and B are simple (no two non-adjacent edges of one polygon meet) and disjoint (no edge of A meets an edge of B);
  * the one-variable Alexander polynomial (Wirtinger presentation, Fox calculus, Bareiss determinant, normalised up to +-t^k
    and t -> 1/t), in two projections, and compares it with that of the torus link T(2, 2|lk|) in both orientations;
  * for the pentagon: which of its edges lie on the boundary of its convex hull.
Usage: python3 check_examples.py   (run from this folder; prints a log)
"""
import json, math, random, itertools, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
rng = random.Random(42)

def det3(a, b, c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def randmat():
    while True:
        M = [[rng.randint(-9, 9) for _ in range(3)] for _ in range(3)]
        if det3(*M) > 0: return M
def apply(M, P): return [tuple(sum(M[k][l]*x[l] for l in range(3)) for k in range(3)) for x in P]

def lk(A, B):
    """Linking number by crossing count in a random projection; returns (A over B sum, B over A sum)."""
    M = randmat(); A = apply(M, A); B = apply(M, B); sa = sb = 0
    for i in range(len(A)):
        p, q = A[i], A[(i+1) % len(A)]
        for j in range(len(B)):
            r, s = B[j], B[(j+1) % len(B)]
            d1 = (q[0]-p[0], q[1]-p[1]); d2 = (s[0]-r[0], s[1]-r[1]); den = d1[0]*d2[1]-d1[1]*d2[0]
            assert den != 0, "degenerate projection"
            w = (r[0]-p[0], r[1]-p[1]); t = (w[0]*d2[1]-w[1]*d2[0])/den; u = (w[0]*d1[1]-w[1]*d1[0])/den
            assert t not in (0, 1) and u not in (0, 1), "degenerate projection"
            if 0 < t < 1 and 0 < u < 1:
                za = p[2]+t*(q[2]-p[2]); zb = r[2]+u*(s[2]-r[2]); assert za != zb
                sg = 1 if den > 0 else -1
                if za > zb: sa += sg
                else: sb -= sg
    return sa, sb

def segments_meet(p, q, r, s):
    """Exact test whether closed segments pq and rs in R^3 meet."""
    n = det3(sub(q, p), sub(r, p), sub(s, p))
    if n != 0: return False          # not coplanar: skew lines, segments disjoint
    # coplanar: test in a coordinate plane where the projection is injective
    d = sub(q, p); e = sub(s, r)
    nrm = (d[1]*e[2]-d[2]*e[1], d[2]*e[0]-d[0]*e[2], d[0]*e[1]-d[1]*e[0])
    if nrm == (0, 0, 0):
        w = sub(r, p); nrm = (d[1]*w[2]-d[2]*w[1], d[2]*w[0]-d[0]*w[2], d[0]*w[1]-d[1]*w[0])
        if nrm == (0, 0, 0): return True   # collinear: treat as meeting (degenerate)
    k = max(range(3), key=lambda i: abs(nrm[i])); ax = [i for i in range(3) if i != k]
    P2 = lambda v: (v[ax[0]], v[ax[1]])
    a, b, c, dd = P2(p), P2(q), P2(r), P2(s)
    def o(x, y, z): v = (y[0]-x[0])*(z[1]-x[1]) - (y[1]-x[1])*(z[0]-x[0]); return (v > 0) - (v < 0)
    o1, o2, o3, o4 = o(a, b, c), o(a, b, dd), o(c, dd, a), o(c, dd, b)
    if o1 != o2 and o3 != o4: return True
    return any(oo == 0 for oo in (o1, o2, o3, o4))
def simple(P):
    n = len(P)
    for i in range(n):
        for j in range(i+2, n):
            if i == 0 and j == n-1: continue
            if segments_meet(P[i], P[(i+1) % n], P[j], P[(j+1) % n]): return False
    return len(set(P)) == n
def disjoint(A, B):
    return not any(segments_meet(A[i], A[(i+1) % len(A)], B[j], B[(j+1) % len(B)]) for i in range(len(A)) for j in range(len(B)))

# ---- Alexander polynomial (integer polynomials as coefficient lists, low degree first) ----
def padd(a, b):
    n = max(len(a), len(b)); r = [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
def pneg(a): return [-x for x in a]
def pmul(a, b):
    if a == [0] or b == [0]: return [0]
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i+j] += x*y
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
def pdiv_exact(a, b):
    a = a[:]; q = [0]*max(1, len(a)-len(b)+1)
    while len(a) >= len(b) and a != [0]:
        c = Fr(a[-1], b[-1]); assert c.denominator == 1
        c = int(c); d = len(a)-len(b); q[d] = c
        for i, y in enumerate(b): a[i+d] -= c*y
        while len(a) > 1 and a[-1] == 0: a.pop()
    assert all(x == 0 for x in a)
    while len(q) > 1 and q[-1] == 0: q.pop()
    return q
def bareiss(M):
    n = len(M); M = [[r[:] for r in row] for row in M]; prev = [1]; sign = 1
    for k in range(n-1):
        if M[k][k] == [0]:
            sw = next((i for i in range(k+1, n) if M[i][k] != [0]), None)
            if sw is None: return [0]
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = pdiv_exact(padd(pmul(M[i][j], M[k][k]), pneg(pmul(M[i][k], M[k][j]))), prev)
        prev = M[k][k]
    return M[n-1][n-1] if sign > 0 else pneg(M[n-1][n-1])
def normalize(p):
    while len(p) > 1 and p[0] == 0: p = p[1:]
    if p[-1] < 0: p = pneg(p)
    q = p[::-1]
    if q[-1] < 0: q = pneg(q)
    return min(p, q)
def alexander(comps):
    M = randmat(); P = [apply(M, c) for c in comps]
    edges = [(ci, i, c[i], c[(i+1) % len(c)]) for ci, c in enumerate(P) for i in range(len(c))]
    ev = {(e[0], e[1]): [] for e in edges}; cross = []
    for a in range(len(edges)):
        for b in range(a+1, len(edges)):
            ca, ia, p, q = edges[a]; cb, ib, r, s = edges[b]
            if ca == cb and (ia == ib or (ia+1) % len(P[ca]) == ib or (ib+1) % len(P[ca]) == ia): continue
            d1 = (q[0]-p[0], q[1]-p[1]); d2 = (s[0]-r[0], s[1]-r[1]); den = d1[0]*d2[1]-d1[1]*d2[0]
            if den == 0: continue
            w = (r[0]-p[0], r[1]-p[1]); t = (w[0]*d2[1]-w[1]*d2[0])/den; u = (w[0]*d1[1]-w[1]*d1[0])/den
            if 0 < t < 1 and 0 < u < 1:
                za = p[2]+t*(q[2]-p[2]); zb = r[2]+u*(s[2]-r[2]); assert za != zb
                if za > zb: ov, un, to, tu, dov, dun = (ca, ia), (cb, ib), t, u, d1, d2
                else: ov, un, to, tu, dov, dun = (cb, ib), (ca, ia), u, t, d2, d1
                cid = len(cross); cross.append(1 if dov[0]*dun[1]-dov[1]*dun[0] > 0 else -1)
                ev[ov].append((to, 'o', cid)); ev[un].append((tu, 'u', cid))
    arc_over, inc, out, narc = {}, {}, {}, 0
    for ci, c in enumerate(P):
        seq = [(k, cid) for i in range(len(c)) for (t, k, cid) in sorted(ev[(ci, i)])]
        unders = [j for j, (k, cid) in enumerate(seq) if k == 'u']
        if not unders:
            for (k, cid) in seq: arc_over[cid] = narc
            narc += 1; continue
        m = len(unders)
        for jj in range(m):
            a = narc+jj; j0 = unders[jj]; j1 = unders[(jj+1) % m]
            out[seq[j0][1]] = a; inc[seq[j1][1]] = a; idx = j0+1
            while True:
                idx %= len(seq)
                if idx == j1: break
                if seq[idx][0] == 'o': arc_over[seq[idx][1]] = a
                idx += 1
        narc += m
    Mx = [[[0] for _ in range(narc)] for _ in range(len(cross))]
    for cid, sg in enumerate(cross):
        o, i, j = arc_over[cid], inc[cid], out[cid]
        ent = [(o, [1, -1]), (i, [0, 1]), (j, [-1])] if sg > 0 else [(o, [1, -1]), (i, [-1]), (j, [0, 1])]
        for col, pv in ent: Mx[cid][col] = padd(Mx[cid][col], pv)
    return normalize(bareiss([row[:-1] for row in Mx[:-1]]))
def torus2(k, N=120, R=3.0, r=1.0):
    out = []
    for j in range(2):
        pts = []
        for s in range(N):
            th = 2*math.pi*s/N; ph = k*th + j*math.pi
            pts.append(tuple(Fr(v).limit_denominator(10**6) for v in ((R+r*math.cos(ph))*math.cos(th), (R+r*math.cos(ph))*math.sin(th), r*math.sin(ph))))
        out.append(pts)
    return out

def F(P): return [tuple(Fr(x) for x in v) for v in P]
def main():
    q = json.load(open(os.path.join(DATA, "quadrilateral_examples.json")))
    pf = json.load(open(os.path.join(DATA, "pentagon_family.json")))
    cases = [(f"quadrilateral vs {n}-gon", F(q[n]["A"]), F(q[n]["B"]), q[n]["lk"]) for n in sorted(q, key=int)]
    A5 = F(pf["A"])
    cases += [(f"pentagon vs {n}-gon", A5, F(pf[n]["B"]), pf[n]["lk"]) for n in sorted((k for k in pf if k != "A"), key=int)]
    p9 = json.load(open(os.path.join(DATA, "pentagon_9gon.json")))
    cases += [("pentagon vs 9-gon (batch 61 pair)", F(p9["A_pentagon"]), F(p9["B_9gon"]), p9["lk"])]
    tref = {}
    for k in range(1, 14):
        c = torus2(k); par = tuple(alexander(c)); tref[k] = {par, tuple(alexander([c[0], c[1][::-1]]))}
        expected = tuple(normalize([(-1)**i for i in range(2*k)]))
        print(f"validation T(2,{2*k}): Alexander (parallel) {list(par)} equals 1 - t + ... - t^{2*k-1}: {par == expected}")
    ok_all = True
    for name, A, B, claimed in cases:
        vals = [lk(A, B) for _ in range(3)]
        flat = [v for pair in vals for v in pair]
        same = len(set(flat)) == 1 and flat[0] == claimed
        emb = simple(A) and simple(B) and disjoint(A, B)
        p1 = alexander([A, B]); p2 = alexander([A, B]); p3 = alexander([A, B[::-1]])
        torus = bool({tuple(p1), tuple(p3)} & tref.get(abs(claimed), set()))
        ok = same and emb and p1 == p2
        ok_all &= ok
        print(f"{name}: lk={flat[0]} (claimed {claimed}, six counts agree: {same}); simple and disjoint: {emb}; "
              f"Alexander {p1} (projection-independent: {p1 == p2}); equals T(2,{2*abs(claimed)}) in some orientation: {torus}")
    # hull edges of the pentagon
    hull_faces = []
    for t in itertools.combinations(range(5), 3):
        sg = [det3(sub(A5[t[1]], A5[t[0]]), sub(A5[t[2]], A5[t[0]]), sub(A5[j], A5[t[0]])) for j in range(5) if j not in t]
        if all(x > 0 for x in sg) or all(x < 0 for x in sg): hull_faces.append(t)
    hull_edges = {frozenset(e) for f in hull_faces for e in itertools.combinations(f, 2)}
    interior = [(i+1, (i+1) % 5 + 1) for i in range(5) if frozenset((i, (i+1) % 5)) not in hull_edges]
    print(f"pentagon: {len(hull_faces)} hull faces (vertices in convex position: {len(hull_faces) == 6}); "
          f"edges not on the hull (1-indexed): {interior}")
    print("ALL CHECKS PASSED" if ok_all else "SOME CHECK FAILED")
if __name__ == "__main__":
    main()
