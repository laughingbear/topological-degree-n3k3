import sys, random, itertools, time
from math import comb
from degcheck import *
# (1) cyclic shapes, Lean's alternating map, z = (1,n,n^2,n^3)
print("cyclic: n, facets, degree, binom(floor((n-1)/2),2), 12|d|<=2n^2-7n, degree at 3 other z")
for n in range(5, 13):
    X = [[i**k for k in range(5)] for i in range(n)]
    F = facets(X)
    C = [[(-1)**i * i**k for k in range(4)] for i in range(n)]
    z = [n**k for k in range(4)]
    d = degree(X, F, C, z)
    rng = random.Random(n)
    others = []
    while len(others) < 3:
        zz = [rng.randint(-50, 50) for _ in range(4)]
        dd = degree(X, F, C, zz)
        if dd is not None: others.append(dd)
    print(n, len(F), d, comb((n-1)//2, 2), 12*abs(d) <= 2*n*n-7*n, others)
