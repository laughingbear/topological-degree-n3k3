# B382 own exact tools (integers / fractions only for the geometry)
import itertools, random
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def det3(u, v, w):
    return (u[0]*(v[1]*w[2]-v[2]*w[1]) - u[1]*(v[0]*w[2]-v[2]*w[0]) + u[2]*(v[0]*w[1]-v[1]*w[0]))
def orient(P, a, b, c, d):
    A, B, C, D = P[a], P[b], P[c], P[d]
    return det3([B[i]-A[i] for i in range(3)], [C[i]-A[i] for i in range(3)], [D[i]-A[i] for i in range(3)])
def general_position(P):
    n = len(P)
    return all(orient(P, *q) != 0 for q in itertools.combinations(range(n), 4))
def rand_points(n, B, rng):
    while True:
        P = [tuple(rng.randint(-B, B) for _ in range(3)) for _ in range(n)]
        if len(set(P)) == n and general_position(P):
            return P

def placing(P):
    """placing division for the order 0,1,2,...; returns (tets, final hull facets) or None if a point is not outside the hull of the earlier ones"""
    n = len(P)
    hull = []
    for f in itertools.combinations(range(4), 3):
        l = [x for x in range(4) if x not in f][0]
        f = list(f)
        if orient(P, f[0], f[1], f[2], l) > 0:
            f[0], f[1] = f[1], f[0]
        hull.append(tuple(f))
    tets = [(0, 1, 2, 3)]
    for p in range(4, n):
        vis = [f for f in hull if orient(P, f[0], f[1], f[2], p) > 0]
        if not vis:
            return None
        de = set()
        for (i, j, k) in vis:
            de |= {(i, j), (j, k), (k, i)}
        hull = [f for f in hull if f not in vis]
        for (i, j) in de:
            if (j, i) not in de:
                hull.append((i, j, p))
        for f in vis:
            tets.append(tuple(sorted(f + (p,))))
    return tets, hull

def brute_hull(P, S):
    """facets (as sorted triples) and edges of conv of the points with indices S, by brute force; |S|<=3 handled"""
    S = list(S)
    if len(S) <= 3:
        return ([tuple(sorted(S))] if len(S) == 3 else []), set(frozenset(e) for e in itertools.combinations(S, 2))
    facets = []
    for f in itertools.combinations(S, 3):
        sg = set()
        for e in S:
            if e not in f:
                sg.add(orient(P, f[0], f[1], f[2], e) > 0)
                if len(sg) == 2: break
        if len(sg) == 1:
            facets.append(f)
    edges = set()
    for f in facets:
        for e in itertools.combinations(f, 2):
            edges.add(frozenset(e))
    return facets, edges

def vol6_hull(P, S):
    S = list(S)
    if len(S) < 4: return 0
    facets, _ = brute_hull(P, S)
    p0 = S[0]
    return sum(abs(orient(P, p0, f[0], f[1], f[2])) for f in facets if p0 not in f)

def check_triangulation(P, tets, S=None):
    """exact check that tets is a face-to-face division of conv(S) (S = all corners by default)"""
    n = len(P)
    if S is None: S = range(n)
    facets, _ = brute_hull(P, S)
    facets = set(tuple(sorted(f)) for f in facets)
    tri = {}
    for t in tets:
        for f in itertools.combinations(t, 3):
            o = [x for x in t if x not in f][0]
            tri.setdefault(f, []).append(o)
    for f, os in tri.items():
        if len(os) == 1:
            if f not in facets: return False
        elif len(os) == 2:
            if (orient(P, f[0], f[1], f[2], os[0]) > 0) == (orient(P, f[0], f[1], f[2], os[1]) > 0): return False
        else:
            return False
    if not all(f in tri for f in facets): return False
    return sum(abs(orient(P, *t)) for t in tets) == vol6_hull(P, S)

def triangles_of(tets):
    s = set()
    for t in tets:
        for f in itertools.combinations(t, 3):
            s.add(f)
    return sorted(s)

def max_family(tris):
    """largest set of triangles no two sharing an edge (integer program, HiGHS); returns (size, members)"""
    if not tris: return 0, []
    eid = {}
    for t in tris:
        for e in itertools.combinations(t, 2):
            eid.setdefault(e, len(eid))
    A = lil_matrix((len(eid), len(tris)))
    for j, t in enumerate(tris):
        for e in itertools.combinations(t, 2):
            A[eid[e], j] = 1
    res = milp(c=-np.ones(len(tris)), constraints=LinearConstraint(A.tocsr(), -np.inf, 1), integrality=np.ones(len(tris)), bounds=Bounds(0, 1))
    assert res.status == 0, res.message
    mem = [tris[j] for j in range(len(tris)) if res.x[j] > 0.5]
    used = set()
    for t in mem:
        for e in itertools.combinations(t, 2):
            assert e not in used
            used.add(e)
    assert len(mem) == round(-res.fun)
    return len(mem), mem

def max_family_bb(tris):
    """own exact branch and bound (cross-check of the integer program on small cases)"""
    eid = {}
    masks = []
    for t in tris:
        m = 0
        for e in itertools.combinations(t, 2):
            m |= 1 << eid.setdefault(e, len(eid))
        masks.append(m)
    best = [0]
    order = sorted(range(len(tris)), key=lambda j: sum(bin(masks[j] & masks[k]).count('1') > 0 for k in range(len(tris))))
    masks = [masks[j] for j in order]
    def rec(idx, used, cnt):
        if cnt + (len(masks) - idx) <= best[0]: return
        if idx == len(masks):
            best[0] = cnt; return
        if not (masks[idx] & used):
            rec(idx + 1, used | masks[idx], cnt + 1)
        rec(idx + 1, used, cnt)
    rec(0, 0, 0)
    return best[0]
