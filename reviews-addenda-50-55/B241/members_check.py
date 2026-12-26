#!/usr/bin/env python3
"""B241: control of the line sweep. Every (cell, row, hub) seen at a right or left end must be an exact edge [p+p', b]
of conv((P+P') u B) (exact edge test), and we report how many exact members the sweep sees. Usage: members_check.py n seed rho T S"""
import sys
from fractions import Fraction as F
sys.argv += []
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import t1check as t
n, seed, rho, T, S = map(int, sys.argv[1:6])
P, Pp, B = t.make('lattice', n, seed, T=T, rho=rho)
rank = None
rows = t.rows_of(Pp)
seen = set()
for (j, lo, hi) in rows:
    if lo is None: lo = hi - 2
    if hi is None: hi = lo + 2
    for k in range(S):
        y = lo + (hi - lo) * F(2 * k + 1, 2 * S)
        R, L = t.line_ends(P, Pp, B, y, rank)
        for (bi, v, i) in R + L: seen.add((i, j, bi))
S3 = [tuple(P[i][c] + Pp[k][c] for c in range(3)) for i in range(len(P)) for k in range(len(Pp))] + list(B)
bad = sum(1 for (i, j, bi) in seen if t.is_edge(tuple(P[i][c] + Pp[j][c] for c in range(3)), B[bi], S3) is not True)
allm = 0
for i in range(len(P)):
    for j in range(len(Pp)):
        u = tuple(P[i][c] + Pp[j][c] for c in range(3))
        for bi in range(len(B)):
            if t.is_edge(u, B[bi], S3) is True: allm += 1
print('hubs', len(B), 'sweep triples', len(seen), 'not exact edges', bad, 'exact members in all', allm)
