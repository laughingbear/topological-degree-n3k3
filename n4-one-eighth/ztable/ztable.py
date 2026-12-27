#!/usr/bin/env python3
"""Clause file for the table Z of the paper (Section "The table Z", rules R1 to R5).

usage: python3 ztable.py OUT.cnf 00 01 10 11 02 03 12 13 20 21 30 31 22 23 32 33
Each argument "ij" is a member (a_i, b_j, x_m); m = position in the list = order in time.
Points: a_0..a_3 = 0..3, b_0..b_3 = 4..7, x_m = 8+m.   Only the standard library is used.
Written from the text of the paper alone (AI, December 27, 2026).
"""
import sys
from itertools import combinations, product

out, mem = sys.argv[1], [(int(s[0]), int(s[1])) for s in sys.argv[2:]]
M = len(mem); N = 8 + M
hub = lambda p: p >= 8
grp = lambda p: 0 if p < 4 else 1 if p < 8 else 2
num = {}

def lit(pts, t=None):
    """signed number of O(p,q,r) (three points) or L_t(p,q,r,s) (four points)"""
    s, l = 1, list(pts)
    for i in range(len(l)):
        for j in range(i + 1, len(l)):
            if l[i] > l[j]: s = -s
    key = (t,) + tuple(sorted(l))
    return s * num.setdefault(key, len(num) + 1)

f = open(out, "w"); f.write(" " * 40 + "\n"); cnt = 0
def clause(c):
    global cnt
    f.write(" ".join(map(str, c)) + " 0\n"); cnt += 1

def relation(pairs):
    """x1*y1 + x2*y2 + x3*y3 = 0 with nonzero terms: the three products do not all have one sign"""
    for s in (1, -1):
        for u in product((1, -1), repeat=3):
            c = []
            for (x, y), e in zip(pairs, u): c += [-e * x, -e * s * y]
            clause(c)

few = lambda k: (S for S in combinations(range(N), k) if sum(map(hub, S)) <= 2)
def times(S):
    h = [p - 8 for p in S if hub(p)]
    return h if len(h) == 2 else range(M)

# R1: all triangles (a, b, x) turn the same way
for a in range(4):
    for b in range(4, 8):
        for x in range(8, N): clause([lit((a, b, x))])
# R2: separation of the three groups, for every four points
for S in few(4):
    w = [(-1) ** i * lit(S[:i] + S[i + 1:]) for i in range(4)]
    for g in range(3):
        inside = [grp(p) == g for p in S]
        if any(inside) and not all(inside):
            for s in (1, -1): clause([(-s if z else s) * v for z, v in zip(inside, w)])
# R3: three-term relations for five points, with and without the vertical direction in the common pair
for S in few(5):
    for p in S:
        a, b, c, d = [q for q in S if q != p]
        relation([(lit((p, a, b)), lit((p, c, d))), (-lit((p, a, c)), lit((p, b, d))), (lit((p, a, d)), lit((p, b, c)))])
    for t in times(S):
        for p, q in combinations(S, 2):
            # the four others are three points u, v, w and the vertical direction
            u, v, w = [r for r in S if r not in (p, q)]
            L = lambda *z: lit((p, q) + z, t)
            relation([(L(u, v), lit((p, q, w))), (-L(u, w), lit((p, q, v))), (L(v, w), lit((p, q, u)))])
# R4: L_t is affine in t, so it changes its sign at most once
for S in few(4):
    if sum(map(hub, S)) <= 1:
        for i, j, k in combinations(range(M), 3):
            for s in (1, -1): clause([-s * lit(S, i), s * lit(S, j), -s * lit(S, k)])
# R5: at the time of member m every other point lies above the plane of (a_i, b_j, x_m)
for m, (i, j) in enumerate(mem):
    for p in range(N):
        if p not in (i, 4 + j, 8 + m): clause([lit((i, 4 + j, 8 + m, p), m)])
f.seek(0); f.write("p cnf %d %d" % (len(num), cnt)); f.close()
print("variables", len(num), "clauses", cnt)
