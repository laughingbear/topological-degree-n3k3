# Referee's independent reference implementation (exact integer arithmetic; no code shared with the authors).
#   facets of C(V,4), exact degree, exact link degree at a generic integer u, chirotope of the lifted points,
#   the fan of Lemma W evaluated (a) geometrically on the twisted vectors, (b) from chirotope signs only.
import itertools, random

def det4(m):
    (a, b, c, d), (e, f, g, h), (i, j, k, l), (p, q, r, s) = m
    return (a * (f * (k * s - l * r) - g * (j * s - l * q) + h * (j * r - k * q))
            - b * (e * (k * s - l * r) - g * (i * s - l * p) + h * (i * r - k * p))
            + c * (e * (j * s - l * q) - f * (i * s - l * p) + h * (i * q - j * p))
            - d * (e * (j * r - k * q) - f * (i * r - k * p) + g * (i * q - j * p)))

def sgn(x): return (x > 0) - (x < 0)

def facets(V):
    """pairs of disjoint cyclic edges; each edge written in the cyclic direction (closing edge = (V-1, 0));
    the sign of det does not depend on which edge is written first (swapping two pairs is an even permutation)"""
    E = [(i, (i + 1) % V) for i in range(V)]
    return [E[a] + E[c] for a in range(V) for c in range(a + 1, V) if not set(E[a]) & set(E[c])]

def coords_signs(C, G, u):
    """signs of the coordinates of u in the basis (C_g, g in G) and sign of det C_G  (Cramer, exact)"""
    rows = [C[g] for g in G]; D = det4(rows); out = []
    for t in range(4):
        r2 = list(rows); r2[t] = u; out.append(sgn(det4(r2)) * sgn(D))
    return out, sgn(D)

def deg(C, u, F=None):
    F = F or facets(len(C)); tot = 0
    for G in F:
        lam, s = coords_signs(C, G, u); assert s != 0 and 0 not in lam, 'not generic'
        if all(x > 0 for x in lam): tot += s
    return tot

def linkdeg(C, v, u, F=None):
    """w_v = sum over facets G containing v of s_G [coordinates of u at the three other vertices are positive]"""
    F = F or facets(len(C)); tot = 0
    for G in F:
        if v in G:
            lam, s = coords_signs(C, G, u); assert s != 0 and 0 not in lam, 'not generic'
            if all(lam[t] > 0 for t in range(4) if G[t] != v): tot += s
    return tot

def lift(P): return [tuple(p) + (1,) for p in P]
def twist(C, N): return [tuple(-x for x in c) if k in N else tuple(c) for k, c in enumerate(C)]
def randu(rng, B=997): return tuple(rng.randint(-B, B) for _ in range(4))

def chirotope(L):
    """chi[S] for sorted 4-subsets S: sign det of the rows L_k, k in S increasing"""
    chi = {}
    for S in itertools.combinations(range(len(L)), 4):
        chi[S] = sgn(det4([L[k] for k in S])); assert chi[S] != 0, 'zero minor'
    return chi

def permsign(T):
    s = 1; T = list(T)
    for i in range(4):
        for j in range(i + 1, 4):
            if T[i] > T[j]: s = -s
    return s

def chiN(chi, T, N):
    """sign of det of the rows of the twisted map L^(N) taken in the order T (from chirotope signs only)"""
    return permsign(T) * chi[tuple(sorted(T))] * (-1) ** len(set(T) & set(N))

def fan_signs(chi, V, u, N, side, F=None):
    """fan of Lemma W at u in L^(N) from signs only.  side=+1: apex u-1, test vector -C_{u+1}; side=-1: apex u+1,
    test vector -C_{u-1}.  Returns the list of slot marks (+1, -1, 0) for slots (j, j+1), j = u+2 .. u-3."""
    F = F or facets(V); byset = {frozenset(G): G for G in F}
    apex, q = (u - side) % V, (u + side) % V; marks = []
    for j in [(u + i) % V for i in range(2, V - 2)]:
        G = byset[frozenset((apex, u, j, (j + 1) % V))]; s = chiN(chi, G, N); cov = True
        for t in range(4):
            if G[t] == u: continue
            T = list(G); T[t] = q
            # coordinate of -C_q at G[t] = -det(G with G[t] -> q)/det(G) > 0
            if chiN(chi, T, N) != -s: cov = False
        marks.append(s if cov else 0)
    return marks

def fan_geom(L, u, N, side, F=None):
    """the same fan evaluated on the actual twisted vectors (no chirotope bookkeeping)"""
    V = len(L); F = F or facets(V); byset = {frozenset(G): G for G in F}; C = twist(L, N)
    apex, q = (u - side) % V, (u + side) % V; d = tuple(-x for x in C[q]); marks = []
    for j in [(u + i) % V for i in range(2, V - 2)]:
        G = byset[frozenset((apex, u, j, (j + 1) % V))]; lam, s = coords_signs(C, G, d)
        marks.append(s if all(lam[t] > 0 for t in range(4) if G[t] != u) else 0)
    return marks

def randpts(V, rng, B=60):
    while True:
        P = [tuple(rng.randint(-B, B) for _ in range(3)) for _ in range(V)]
        L = lift(P)
        if all(det4([L[k] for k in S]) != 0 for S in itertools.combinations(range(V), 4)): return P
