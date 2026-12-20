"""Batch 67 referee: exact integer geometry on S^3 (independent implementation).
Points are integer vectors in Z^4 (directions); arcs are short geodesic arcs = positive cones of two vectors."""
import random
from itertools import permutations

class Degenerate(Exception):
    pass

def sg(x):
    return (x > 0) - (x < 0)

def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))

def det4(a, b, c, d):
    # Laplace along first row
    r = (a, b, c, d)
    s = 0
    for k in range(4):
        m = [tuple(x[i] for i in range(4) if i != k) for x in (b, c, d)]
        s += (-1)**k * a[k] * det3(*m)
    return s

def ker5(v):
    """r with sum r_k v_k = 0 (Cramer)."""
    return [(-1)**k * det4(*[v[i] for i in range(5) if i != k]) for k in range(5)]

def neg(p):
    return tuple(-x for x in p)

def poly_edges(P):
    n = len(P)
    return [(P[i], P[(i+1) % n]) for i in range(n)]

# ---------- linking number, method 1: fan (2-chain) intersection ----------
def arc_meets_tri(q0, q1, a, b, c):
    """signed intersection of arc cone(q0,q1) with spherical triangle cone(a,b,c); orientation sign det(a,b,c,q1)."""
    for x in (q0, q1):
        for t in (a, b, c):
            if x == t:
                raise Degenerate      # curves meet
            if x == neg(t):
                return 0              # antipodal shared vertex: no intersection (see report)
    r = ker5([q0, q1, a, b, c])
    if 0 in r:
        raise Degenerate
    s = [sg(x) for x in r]
    if s[0] == s[1] and s[2] == s[3] == s[4] == -s[0]:
        d = det4(a, b, c, q1)
        if d == 0:
            raise Degenerate
        return sg(d)
    return 0

_APEX = (1000003, -999331, 777767, 1234577)
def lk_fan(A, B, q=_APEX):
    """lk(A,B) via the cone 2-chain sum cone(q,u,v) over edges (u,v) of the 1-cycle A (q generic apex),
    intersected with the arcs of B. A, B: lists of edges (pairs), each a 1-cycle."""
    tris = [(q, u, v) for (u, v) in A]
    tot = 0
    for (q0, q1) in B:
        for (a, b, c) in tris:
            tot += arc_meets_tri(q0, q1, a, b, c)
    return tot

# ---------- method 2: join / cone count from an apex ----------
def in_cone4(c, v):
    """is c in the open positive cone of the 4 vectors v?  (c = sum lam_k v_k, lam>0)"""
    r = ker5([v[0], v[1], v[2], v[3], c])
    if 0 in r:
        raise Degenerate
    s = [sg(x) for x in r]
    return s[0] == s[1] == s[2] == s[3] == -s[4]

def join_count(A, B, c):
    """sum over edge pairs (alpha in A, beta in B) of sign det(alpha,beta)[c in cone(alpha,beta)]."""
    tot = 0
    for (a0, a1) in A:
        for (b0, b1) in B:
            d = det4(a0, a1, b0, b1)
            if d == 0:
                continue  # degenerate cone (shared vertex etc.)
            if in_cone4(c, (a0, a1, b0, b1)):
                tot += sg(d)
    return tot

def rand_vec(rng, R):
    while True:
        v = tuple(rng.randint(-R, R) for _ in range(4))
        if any(v):
            return v

def perturb(P, rng, M=10**12, r=1000):
    return [tuple(M*x + rng.randint(-r, r) for x in p) for p in P]
