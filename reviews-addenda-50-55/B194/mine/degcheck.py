"""B194 own exact check (written from the Lean definitions / page statements, before reading authors' python).
Shapes: V points p in Z^4, vectors x=(1,p) in Z^5 (Lean: Config, IsFacet).  Facet = 4-set with all other
points strictly on one side of its hyperplane.  Orientation: sign det(a,b,c,d,w), w = sum of all x (Lean orient).
Degree at z: sum over facets of orient * sign det(Ca,Cb,Cc,Cd) * [z in open cone]  (Lean shapeDegree).
All arithmetic in Python integers."""
import itertools, random, sys
from math import comb

def det(m):
    # Bareiss, exact integer determinant
    m = [row[:] for row in m]; n = len(m); sign = 1; prev = 1
    for k in range(n-1):
        if m[k][k] == 0:
            for i in range(k+1, n):
                if m[i][k] != 0:
                    m[k], m[i] = m[i], m[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                m[i][j] = (m[i][j]*m[k][k] - m[i][k]*m[k][j]) // prev
        prev = m[k][k]
    return sign*m[n-1][n-1]

def sgn(x): return (x > 0) - (x < 0)

def general_position(X):
    for S in itertools.combinations(X, 5):
        if det(list(S)) == 0: return False
    return True

def facets(X):
    F = []
    n = len(X)
    for t in itertools.combinations(range(n), 4):
        s = set()
        for j in range(n):
            if j in t: continue
            s.add(sgn(det([X[i] for i in t] + [X[j]])))
        if len(s) == 1 and 0 not in s: F.append(t)
    return F

def orient(X, t):
    w = [sum(x[k] for x in X) for k in range(5)]
    return sgn(det([X[i] for i in t] + [w]))

def cov(a, b, c, d, z):
    D = det([a, b, c, d])
    if D == 0: return None
    Ds = [det([z, b, c, d]), det([a, z, c, d]), det([a, b, z, d]), det([a, b, c, z])]
    if 0 in Ds: return None  # not Reg
    return sgn(D) if all(sgn(x) == sgn(D) for x in Ds) else 0

def degree(X, F, C, z):
    tot = 0
    for t in F:
        c = cov(C[t[0]], C[t[1]], C[t[2]], C[t[3]], z)
        if c is None: return None
        tot += orient(X, t) * c
    return tot

def edge_stats(V, F):
    deg = {}
    for t in F:
        for e in itertools.combinations(t, 2): deg[e] = deg.get(e, 0) + 1
    E = len(deg); M = comb(V, 2) - E
    E3 = sum(1 for k in deg.values() if k == 3); E4 = sum(1 for k in deg.values() if k == 4)
    E6 = sum(1 for k in deg.values() if k == 6); Odd = sum(1 for k in deg.values() if k % 2)
    return E, M, E3, E4, E6, Odd

def six_bounds(V, M, E3, E4, Odd, d):
    a = abs(d)
    return [12*a <= 2*V*V - 7*V - M, 64*a <= 9*V*V - 39*V + 18*M + 10*E3,
            64*a <= 9*V*V - 39*V + 18*M + 5*Odd, 32*a <= 5*V*V - 19*V - 4*M + Odd,
            144*a <= 24*V*V - 84*V - 12*M - 5*E4, 192*a <= 32*V*V - 112*V + 14*M - 10*E4]

def rand_shape(V, R, rng):
    while True:
        P = [tuple(rng.randint(-R, R) for _ in range(4)) for _ in range(V)]
        if len(set(P)) < V: continue
        X = [[1] + list(p) for p in P]
        if not general_position(X): continue
        F = facets(X)
        used = set(i for t in F for i in t)
        if len(used) == V: return X, F
