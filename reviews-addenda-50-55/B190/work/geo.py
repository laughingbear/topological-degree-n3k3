# Exact geometry for points in R^4 (homogeneous rows with positive last coordinate). Reader B, own code.
from fractions import Fraction
from itertools import combinations
from math import lcm
import re, ast

def det(M):
    # fraction-free Bareiss, exact integers
    M = [list(r) for r in M]; n = len(M); sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for i in range(k+1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
        prev = M[k][k]
    return sign*M[n-1][n-1]

def sgn(x): return (x > 0) - (x < 0)

def homog(pt):
    # pt: list of 4 Fractions -> integer row (x1..x4,w), w>0
    fr = [Fraction(c) for c in pt]
    L = 1
    for c in fr: L = lcm(L, c.denominator)
    return [int(c*L) for c in fr] + [L]

def parse_fraclist(line):
    # "id: [[a/b, ...], ...]"  (also with tuples)
    idp, rest = line.split(':', 1)
    rest = re.sub(r'(-?\d+)/(\d+)', r'"\1/\2"', rest)
    pts = ast.literal_eval(rest.strip())
    return idp.strip(), [homog([Fraction(c) for c in p]) for p in pts]

def chirotope(P):
    V = len(P); chi = {}
    for S in combinations(range(V), 5):
        d = det([P[i] for i in S])
        if d == 0: raise ValueError('not in general position %s' % (S,))
        chi[S] = sgn(d)
    return chi

def chi_ordered(chi, seq):
    # sign of det of rows in the given order
    s = sorted(seq); perm = [s.index(x) for x in seq]
    # parity of permutation
    par = 0; p = perm[:]
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; par ^= 1
    return chi[tuple(s)] * (-1 if par else 1)

def facets(chi, V):
    F = []
    for T in combinations(range(V), 4):
        sides = set()
        for p in range(V):
            if p in T: continue
            sides.add(chi_ordered(chi, list(T)+[p]))
            if len(sides) > 1: break
        if len(sides) == 1: F.append(T)
    return F
