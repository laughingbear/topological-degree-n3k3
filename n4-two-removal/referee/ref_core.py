"""Referee's own exact routines, written from CLAIMS.md section 0 only (before reading ours/).
All sign/count decisions use Python integers or Fractions."""
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
import random


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def det4(a, b, c, d):
    # cofactor expansion along the first coordinate, exact for ints / Fractions
    m = (a, b, c, d)
    tot = 0
    for i in range(4):
        r = [m[k][1:] for k in range(4) if k != i]
        tot += (-1) ** i * m[i][0] * det3(*r)
    return tot


def sgn(x):
    return (x > 0) - (x < 0)


def all_minors_nonzero(C):
    return all(det4(*(C[i] for i in S)) != 0 for S in combinations(range(len(C)), 4))


def facets_of(verts):
    """verts: sorted tuple of labels (cyclic order). Facets = two disjoint edges of the cycle."""
    n = len(verts)
    out = []
    for a in range(n):
        for b in range(a + 1, n):
            ea = {a, (a + 1) % n}
            eb = {b, (b + 1) % n}
            if ea & eb:
                continue
            out.append(tuple(sorted(verts[x] for x in ea | eb)))
    return sorted(set(out))


@lru_cache(maxsize=None)
def eps_table(V, verts):
    """epsilon_G for every facet of the polytope on `verts` (labels of C(V,4)), by section 0:
    sign det(P_g - c), P_i = (t,t^2,t^3,t^4), t=(i+1)/V, c = mean over verts. Exact."""
    P = {i: tuple(Fraction(i + 1, V) ** k for k in (1, 2, 3, 4)) for i in verts}
    c = tuple(sum(P[i][k] for i in verts) / len(verts) for k in range(4))
    tab = {}
    for G in facets_of(verts):
        rows = [tuple(P[g][k] - c[k] for k in range(4)) for g in G]
        e = sgn(det4(*rows))
        assert e != 0
        tab[G] = e
    return tab


def in_open_cone(C, G, u):
    """is u a strictly positive combination of C_g, g in G?  (Cramer, exact). Returns None if degenerate."""
    D = det4(*(C[g] for g in G))
    assert D != 0
    for i in range(4):
        rows = [C[g] for g in G]
        rows[i] = u
        di = det4(*rows)
        if di == 0:
            return None
        if sgn(di) != sgn(D):
            return False
    return True


def deg_u(C, V, verts, u):
    tab = eps_table(V, tuple(verts))
    tot = 0
    for G, e in tab.items():
        r = in_open_cone(C, G, u)
        if r is None:
            raise ValueError("u not generic")
        if r:
            tot += e * sgn(det4(*(C[g] for g in G)))
    return tot


def M4(C, V, verts, v):
    tab = eps_table(V, tuple(verts))
    u = tuple(-x for x in C[v])
    tot = 0
    for G, e in tab.items():
        if v in G:
            continue
        r = in_open_cone(C, G, u)
        if r is None:
            raise ValueError("degenerate")
        if r:
            tot += e * sgn(det4(*(C[g] for g in G)))
    return tot


def deg(C, V=None, removed=()):
    """degree of the map restricted to the vertices outside `removed` (via M4 at the first vertex)."""
    V = V or len(C)
    verts = tuple(i for i in range(V) if i not in removed)
    return M4(C, V, verts, verts[0])


def costs(C):
    V = len(C)
    d = deg(C)
    c = [d - deg(C, V, (j,)) for j in range(V)]
    a = [d - deg(C, V, (j, (j + 1) % V)) for j in range(V)]
    return d, c, a


def pair_costs(C):
    V = len(C)
    d = deg(C)
    return {(j, k): d - deg(C, V, (j, k)) for j in range(V) for k in range(j + 1, V)}


def rand_map(V, R=30, rng=random):
    while True:
        C = [tuple(rng.randint(-R, R) for _ in range(4)) for _ in range(V)]
        if all_minors_nonzero(C):
            return C


# ---------- linking numbers on S^3 (referee's own convention) ----------
def arc_tri(C, a, b, p, q, r):
    """signed intersection of the geodesic arc (-C_a -> -C_b) with the geodesic triangle (C_p,C_q,C_r).
    Labels overlapping => no intersection (4 or 3 independent vectors; see REVIEW.md)."""
    if len({a, b, p, q, r}) < 5:
        return 0
    w = [tuple(-x for x in C[a]), tuple(-x for x in C[b]), C[p], C[q], C[r]]
    k = []
    for i in range(5):
        rows = [w[t] for t in range(5) if t != i]
        k.append((-1) ** i * det4(*rows))
    s = [sgn(x) for x in k]
    assert 0 not in s
    if s in ([1, 1, -1, -1, -1], [-1, -1, 1, 1, 1]):
        return sgn(det4(C[p], C[q], C[r], w[1]))
    return 0


def lk_anti(C, X, Ycomps):
    """lk(A X, Y): X = cyclic list of labels (closed polygon through C_x), A = antipodal map,
    Y = list of closed polygons (label lists). Y is filled by fans from its first vertex."""
    tot = 0
    n = len(X)
    for Y in Ycomps:
        for i in range(1, len(Y) - 1):
            p, q, r = Y[0], Y[i], Y[i + 1]
            for t in range(n):
                tot += arc_tri(C, X[t], X[(t + 1) % n], p, q, r)
    return tot
