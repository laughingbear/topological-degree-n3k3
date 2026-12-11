"""Item 3: the 2D model (P3) and the hierarchical theorem (P4), own implementation.

Coordinates: M = e_4 (after an orthogonal change of basis); a point C in S^3 minus {+-M} is written C ~ g + h M with
g in S^2 (unit sphere of M^perp = R^3) and h = tan(latitude).  The open path pi = (p_0..p_n) has planar data
g_0..g_n and heights h_0..h_n.  Arc i = (p_{i-1}, p_i), i = 1..n.  Pair (i,j), i+1 < j, is a facet of Gamma = pi + {M}
not containing M; s_ij = sign det(C_{i-1}, C_i, C_{j-1}, C_j).

Derivation used (hand, see report):  with a,b,c,d = g_{i-1}, g_i, g_{j-1}, g_j the vector
    (A,B,G,Dl) = (det(b,c,d), -det(a,c,d), det(a,b,d), -det(a,b,c))
spans the dependences A a + B b + G c + Dl d = 0.  Expanding det4 along the h-column:
    det(C_{i-1},C_i,C_{j-1},C_j) = -(A h_{i-1} + B h_i + G h_{j-1} + Dl h_j)        (*)
+-M in cone(C_t)  <=>  (A,B,G,Dl) all of one sign sigma  (crossing pair);  then with the positive-normalised
coefficients (alpha,..) = sigma*(A,..):  +M in cone <=> ell := alpha h_{i-1}+... > 0  (eta = sign ell), and by (*)
    s_ij = -sigma * eta  =:  iota_ij * eta_ij,     iota_ij = -sigma = -sign det(g_i, g_{j-1}, g_j).
"""
import sys, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *

def frame(M):
    """orthonormal basis (3,4) of M^perp, oriented so that det([B; M]) = +1 (then 4D determinants equal
    determinants in the (g, h) coordinates)."""
    B = perp_basis(M).copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    return B

def planar_data(C, v):
    """(g (n+1,3), h (n+1,), B (3,4)) of pi = Gamma minus v w.r.t. M = C_v;  p_l = C_{v+1+l}."""
    V = len(C); M = C[v]; B = frame(M)
    order = [(v + 1 + l) % V for l in range(V - 1)]
    P = C[order]
    hM = P @ M
    G = P @ B.T                                   # components in M^perp
    nG = np.linalg.norm(G, axis=1)
    return G / nG[:, None], hM / nG, B, M

def build(g, h, B, M):
    """map Gamma with vertex 0 = M and vertices 1..n+1 = unit(g_l + h_l M) (so v = 0, p_l = C_{1+l})."""
    P = g @ B + h[:, None] * M[None, :]
    return unit(np.vstack([M[None, :], P]))

def dependence(a, b, c, d):
    return np.array([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])

def pair_table(g):
    """for every pair (i,j), i+1<j: dict (i,j) -> (crossing?, alpha-vector (positive-normalised if crossing), iota)."""
    n = len(g) - 1; out = {}
    for i in range(1, n + 1):
        for j in range(i + 2, n + 1):
            a, b, c, d = g[i - 1], g[i], g[j - 1], g[j]
            dep = dependence(a, b, c, d)
            sg = np.sign(dep)
            cross = (sg == sg[0]).all()
            if cross:
                sigma = int(sg[0]); out[(i, j)] = (True, sigma * dep, -sigma)
            else:
                out[(i, j)] = (False, dep, 0)
    return out

def X_from_heights(tab, h):
    """X = sum over crossing pairs of iota * eta,  eta = sign(alpha . h_{i-1,i,j-1,j})."""
    X = 0; etas = {}
    for (i, j), (cross, al, io) in tab.items():
        if not cross: continue
        ell = al[0] * h[i - 1] + al[1] * h[i] + al[2] * h[j - 1] + al[3] * h[j]
        assert ell != 0
        e = 1 if ell > 0 else -1; etas[(i, j)] = e; X += io * e
    return X, etas

def raw_pairs_4d(C, v=0):
    """ground truth from 4D: for facets not containing v: (s_t, +1/-1/0 for +M/-M/none in cone), keyed by arc pair."""
    V = len(C); FA = facets(V); s, Minv, _ = signs_and_inv(C)
    L = coords(Minv, C[v][None])[:, 0, :]
    order = [(v + 1 + l) % V for l in range(V - 1)]; pos = {p: l for l, p in enumerate(order)}
    out = {}
    for t, st, lam in zip(FA, s, L):
        if v in t: continue
        assert np.abs(lam).min() > MARGIN
        hit = 1 if (lam > 0).all() else (-1 if (lam < 0).all() else 0)
        i = pos[t[0]] + 1; j = pos[t[2]] + 1          # arcs (p_{i-1},p_i), (p_{j-1},p_j)
        assert pos[t[1]] == i and pos[t[3]] == j
        if i > j: i, j = j, i                          # swapping the two edges is an even permutation
        assert j > i + 1
        out[(i, j)] = (int(st), hit)
    return out

def crossing_direction(g, i, j):
    """direction in which arc j crosses the great circle of arc i: sign <g_j, g_{i-1} x g_i> (0 if no crossing)."""
    nu = np.cross(g[i - 1], g[i]); hj1, hj = g[j - 1] @ nu, g[j] @ nu
    if hj1 * hj > 0: return 0
    return 1 if hj > 0 else -1

def S_by_order(tab, sigma_order):
    """S_l = sum of iota over crossing pairs whose first vertex in the order sigma is l;  returns dict l -> S_l."""
    rank = {l: r for r, l in enumerate(sigma_order)}; S = {}
    for (i, j), (cross, al, io) in tab.items():
        if not cross: continue
        l = min((i - 1, i, j - 1, j), key=lambda a: rank[a]); S[l] = S.get(l, 0) + io
    return S

def steep_heights(tab, order, signs, safety=0.5):
    """heights realising the dominance order exactly, built from the last rank upwards: the magnitude of each vertex is
    twice the largest 'sum of the other three terms' over the crossing pairs it dominates (so each dominated form has the
    sign of its dominant term); returns (h, min ratio)."""
    n1 = len(order); rank = {l: r for r, l in enumerate(order)}
    dom = {l: [] for l in order}
    for (i, j), (cross, al, io) in tab.items():
        if not cross: continue
        verts = (i - 1, i, j - 1, j); l = min(verts, key=lambda a: rank[a]); dom[l].append((verts, al))
    m = np.zeros(n1)
    for l in reversed(order):
        need = 0.0
        for verts, al in dom[l]:
            need = max(need, sum(al[u] * m[verts[u]] for u in range(4) if verts[u] != l) / al[verts.index(l)])
        m[l] = max(2.0 * need, 1e-3 * (m[m > 0].min() if (m > 0).any() else 1.0))
    m /= m.max()
    h = np.array([signs[rank[l]] * m[l] for l in range(n1)])
    return h, float(m[m > 0].min())

def steep_heights_geometric(tab, order, signs, safety=0.5):
    """heights realising the dominance order exactly: |h| decreasing along `order` with ratio rho such that for every
    crossing pair the coefficient of the dominant vertex times |h_dom| exceeds the sum of the other three terms."""
    n1 = len(order); rank = {l: r for r, l in enumerate(order)}
    # worst ratio needed: rho < alpha_dom / (sum of others) for every crossing pair (then geometric decay suffices)
    rho = 1.0
    for (i, j), (cross, al, io) in tab.items():
        if not cross: continue
        verts = (i - 1, i, j - 1, j); r = [rank[a] for a in verts]; m = int(np.argmin(r))
        need = al[m] / (al.sum() - al[m])
        rho = min(rho, need)
    rho *= safety
    h = np.zeros(n1)
    for r, l in enumerate(order): h[l] = signs[r] * rho ** r
    return h, rho

def random_planar_path(n, rng, kind='uniform'):
    if kind == 'uniform':
        return unit(rng.standard_normal((n + 1, 3)))
    # random walk with moderate steps
    g = [unit(rng.standard_normal((1, 3)))[0]]
    for _ in range(n):
        g.append(unit((g[-1] + 0.9 * rng.standard_normal(3))[None])[0])
    return np.array(g)

def outside_in(n1):
    o = []; a, b = 0, n1 - 1
    while a <= b:
        o.append(a)
        if b != a: o.append(b)
        a += 1; b -= 1
    return o

def even_first(n1):
    return [l for l in range(n1) if l % 2 == 0] + [l for l in range(n1) if l % 2 == 1]
