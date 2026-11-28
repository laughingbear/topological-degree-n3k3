"""Referee library, written from the definitions in CLAIMS.md / README.md only.
Nothing here imports or copies ours/.  Everything that decides a sign is exact
(Python ints / Fractions).  Floating point appears only in gauss_* (numerical lk).
"""
from fractions import Fraction
from itertools import combinations
import random


# ---------------------------------------------------------------- exact linear algebra
def det(rows):
    """Exact determinant (rows = list of equal-length lists of ints/Fractions), fraction-free Bareiss."""
    n = len(rows)
    M = [list(r) for r in rows]
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                x = M[i][j] * M[k][k] - M[i][k] * M[k][j]
                M[i][j] = x // prev if isinstance(x, int) and isinstance(prev, int) else Fraction(x) / prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def sgn(x):
    return (x > 0) - (x < 0)


def perm_sign(seq):
    """Sign of the permutation that sorts seq (distinct entries)."""
    s = 1
    seq = list(seq)
    for a in range(len(seq)):
        for b in range(a + 1, len(seq)):
            if seq[a] > seq[b]:
                s = -s
    return s


def rank_and_null(cols):
    """cols: list of vectors (columns).  Returns (rank, basis of null space) exactly."""
    m, n = len(cols[0]), len(cols)
    A = [[Fraction(cols[j][i]) for j in range(n)] for i in range(m)]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -A[i][f]
        basis.append(v)
    return r, basis


# ---------------------------------------------------------------- combinatorics
def gale_facets(V):
    """Pairs of disjoint edges of the V-cycle, as sorted 4-tuples (the CLAIM to be tested)."""
    out = set()
    for i in range(V):
        for j in range(V):
            S = {i, (i + 1) % V, j, (j + 1) % V}
            if len(S) == 4:
                out.add(tuple(sorted(S)))
    return sorted(out)


def hull_facets(P):
    """Facets of conv(P) for points P in Z^4 (or Q^4), by the definition: a 4-subset spanning a
    hyperplane with all other points weakly on one side.  Returns (simplicial facets as sorted
    tuples, list of points that are not vertices, flag 'simplicial')."""
    n = len(P)
    facets, simplicial = [], True
    on_facet = set()
    for S in combinations(range(n), 4):
        base = P[S[0]]
        rows = [[a - b for a, b in zip(P[S[k]], base)] for k in (1, 2, 3)]
        signs = []
        for q in range(n):
            if q in S:
                continue
            signs.append(sgn(det(rows + [[a - b for a, b in zip(P[q], base)]])))
        if all(s == 0 for s in signs):
            continue  # degenerate (affinely dependent 4-set) -- cannot happen for n > 4 points spanning R^4
        if all(s >= 0 for s in signs) or all(s <= 0 for s in signs):
            if any(s == 0 for s in signs):
                simplicial = False
            facets.append(S)
            on_facet.update(S)
    return sorted(facets), sorted(set(range(n)) - on_facet), simplicial


def orient(facets):
    """Coherent orientation by the README rule: if G, G' share a triangle and the missing vertex is at
    0-based position a in sorted G and b in sorted G', then o_G' = -(-1)^(a+b) o_G; o = +1 on the
    first facet (facets sorted lexicographically).  Checks every adjacency (not only a spanning
    tree), that every triangle lies in exactly two facets, and strong connectivity."""
    facets = sorted(tuple(sorted(F)) for F in facets)
    ridges = {}
    for F in facets:
        for a in range(4):
            ridges.setdefault(F[:a] + F[a + 1:], []).append((F, a))
    for R, lst in ridges.items():
        assert len(lst) == 2, ("not a pseudomanifold", R, lst)
    o = {facets[0]: 1}
    stack = [facets[0]]
    while stack:
        F = stack.pop()
        for a in range(4):
            R = F[:a] + F[a + 1:]
            for (G, b) in ridges[R]:
                if G == F:
                    continue
                val = -((-1) ** (a + b)) * o[F]
                if G in o:
                    assert o[G] == val, "orientation rule inconsistent (non-orientable?)"
                else:
                    o[G] = val
                    stack.append(G)
    assert len(o) == len(facets), "not strongly connected"
    return o


def s_values(facets, o, C):
    """s_G = o_G * sign det(C_G), rows in increasing vertex order (README)."""
    out = {}
    for F in facets:
        d = det([C[v] for v in F])
        assert d != 0, "not a vertex map: zero minor"
        out[F] = o[F] * sgn(d)
    return out


def is_vertex_map(C):
    return all(det([C[v] for v in S]) != 0 for S in combinations(range(len(C)), 4))


def in_open_cone(C4, u):
    """u in the open cone of four independent vectors?  Exact, Cramer.  Returns True/False,
    or None if u lies on the boundary of the cone or on a facet hyperplane (u not generic)."""
    d = det(C4)
    lam = [det(C4[:k] + [u] + C4[k + 1:]) for k in range(4)]
    if any(x == 0 for x in lam):
        return None
    return all(sgn(x) == sgn(d) for x in lam)


def n0(facets, s, C, u):
    """n_0(u) from the definition.  Raises if u is not generic."""
    tot = 0
    cover = []
    for F in facets:
        r = in_open_cone([C[v] for v in F], u)
        if r is None:
            raise ValueError("u not generic")
        if r:
            tot += s[F]
            cover.append(F)
    return tot, cover


# ---------------------------------------------------------------- exact intersection number (section 2)
def triangle_arc(w, y):
    """Intersection of the spherical triangle D(w0,w1,w2) = cone(w) ∩ S^3 with the short arc [y0,y1].
    A common point is a solution of a0 w0 + a1 w1 + a2 w2 = b0 y0 + b1 y1 with all coefficients >= 0,
    a != 0, b != 0.  Returns 0 if there is none; +-1 = iota(D, b) of section 2 if there is exactly one
    and it is interior to both; raises ValueError('nontransversal') otherwise.
    The sign is evaluated LITERALLY as sign det(z, w1-w0, w2-w0, y1-y0), not via Lemma C."""
    cols = [w[0], w[1], w[2], [-x for x in y[0]], [-x for x in y[1]]]
    r, null = rank_and_null(cols)
    if r == 4:
        v = null[0]
        if any(x == 0 for x in v):
            # a non-negative solution with a zero coefficient = boundary contact (or no contact)
            if all(x >= 0 for x in v) or all(x <= 0 for x in v):
                raise ValueError("nontransversal")
            return 0
        if not (all(x > 0 for x in v) or all(x < 0 for x in v)):
            return 0
        if v[0] < 0:
            v = [-x for x in v]
        z = [sum(v[k] * w[k][c] for k in range(3)) for c in range(4)]
        d = det([z,
                 [a - b for a, b in zip(w[1], w[0])],
                 [a - b for a, b in zip(w[2], w[0])],
                 [a - b for a, b in zip(y[1], y[0])]])
        if d == 0:
            raise ValueError("nontransversal")
        return sgn(d)
    # rank < 4: look for any non-negative non-zero null vector (minimal positive circuits)
    for k in range(1, 6):
        for S in combinations(range(5), k):
            rr, nn = rank_and_null([cols[i] for i in S])
            if rr == k - 1:
                v = nn[0]
                if all(x > 0 for x in v) or all(x < 0 for x in v):
                    raise ValueError("nontransversal")
    return 0


def chain_dot(triangles, arcs):
    """Sigma . B = sum of iota over all (triangle, arc) pairs; exact."""
    tot, pts = 0, 0
    for w in triangles:
        for y in arcs:
            i = triangle_arc(w, y)
            tot += i
            pts += abs(i)
    return tot, pts


def polygon_arcs(X):
    n = len(X)
    return [(X[i], X[(i + 1) % n]) for i in range(n)]


def neg(X):
    return [[-a for a in x] for x in X]


def chain_boundary_ok(triangles, X):
    """Check formally that d(sum of triangles) = sum of [X_i, X_{i+1}], using the boundary formula of
    section 2: d D(w0,w1,w2) = [w1,w2] - [w0,w2] + [w0,w1].  Vertices are compared as tuples."""
    acc = {}
    def add(a, b, c):
        a, b = tuple(a), tuple(b)
        if (b, a) in acc or a > b:
            a, b, c = b, a, -c
        acc[(a, b)] = acc.get((a, b), 0) + c
    for (w0, w1, w2) in triangles:
        add(w1, w2, 1); add(w0, w2, -1); add(w0, w1, 1)
    for (a, b) in polygon_arcs(X):
        add(a, b, -1)
    return all(v == 0 for v in acc.values())


def fan_chain(X, k=0):
    """Fan from the polygon vertex X_k: triangles D(X_k, X_i, X_{i+1}) for the edges not containing X_k."""
    n = len(X)
    return [(X[k], X[i], X[(i + 1) % n]) for i in range(n) if i != k and (i + 1) % n != k]


def cone_chain(X, apex):
    n = len(X)
    return [(apex, X[i], X[(i + 1) % n]) for i in range(n)]


def lk_exact(X, Y, chain):
    """lk(X-polygon, Y-polygon) := Sigma . Y with d Sigma = X-polygon (section 2), exact."""
    assert chain_boundary_ok(chain, X)
    return chain_dot(chain, polygon_arcs(Y))


# ---------------------------------------------------------------- recover a cyclic (Gale) order
def cyclic_orders(facets, V, limit=None):
    """All orders p (p[0] = 0) such that { {p_i,p_i+1,p_j,p_j+1} } is exactly the facet set."""
    fs = set(tuple(sorted(F)) for F in facets)
    res = []

    def ok(p):
        g = set(tuple(sorted(p[v] for v in F)) for F in gale_facets(V))
        return g == fs

    def rec(p):
        if limit and len(res) >= limit:
            return
        if len(p) == V:
            if ok(p):
                res.append(list(p))
            return
        for v in range(V):
            if v in p:
                continue
            q = p + [v]
            if len(q) >= 4 and tuple(sorted(q[-4:])) not in fs:
                continue
            rec(q)
    rec([0])
    return res


# ---------------------------------------------------------------- random vertex maps
def random_vertex_map(V, rng, bound=9):
    while True:
        C = [[rng.randint(-bound, bound) for _ in range(4)] for _ in range(V)]
        if is_vertex_map(C):
            return C


def random_u(rng, bound=1000):
    return [rng.randint(-bound, bound) for _ in range(4)]
