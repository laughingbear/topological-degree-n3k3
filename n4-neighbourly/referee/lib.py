"""Referee library. Written from the definitions in CLAIMS.md section 0 only; nothing imported/copied from ours/.
Exact integer arithmetic throughout."""
import itertools, json, gzip, random
from fractions import Fraction
from collections import defaultdict, deque

ARCH = '/home/claude/arch/review-2026-11-28/'


def load(name):
    if name.endswith('.gz'):
        with gzip.open(ARCH + name, 'rt') as f:
            return json.load(f)
    with open(ARCH + name) as f:
        return json.load(f)


def norm(facets):
    return sorted(tuple(sorted(G)) for G in facets)


# ---------------------------------------------------------------- determinants
def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def det4(a, b, c, d):
    # Laplace along first two rows (exact for ints / Fractions)
    s0 = a[0] * b[1] - a[1] * b[0]; s1 = a[0] * b[2] - a[2] * b[0]; s2 = a[0] * b[3] - a[3] * b[0]
    s3 = a[1] * b[2] - a[2] * b[1]; s4 = a[1] * b[3] - a[3] * b[1]; s5 = a[2] * b[3] - a[3] * b[2]
    c5 = c[2] * d[3] - c[3] * d[2]; c4 = c[1] * d[3] - c[3] * d[1]; c3 = c[1] * d[2] - c[2] * d[1]
    c2 = c[0] * d[3] - c[3] * d[0]; c1 = c[0] * d[2] - c[2] * d[0]; c0 = c[0] * d[1] - c[1] * d[0]
    return s0 * c5 - s1 * c4 + s2 * c3 + s3 * c2 - s4 * c1 + s5 * c0


def detn(M):
    """generic exact determinant (cofactor expansion), used as a cross-check of det4"""
    n = len(M)
    if n == 1:
        return M[0][0]
    t = 0
    for j in range(n):
        if M[0][j] == 0:
            continue
        t += (-1) ** j * M[0][j] * detn([r[:j] + r[j + 1:] for r in M[1:]])
    return t


def sgn(x):
    return (x > 0) - (x < 0)


# ---------------------------------------------------------------- combinatorics of the complex
def fvector(facets):
    fs = [set() for _ in range(4)]
    for G in facets:
        for k in range(1, 5):
            for s in itertools.combinations(G, k):
                fs[k - 1].add(s)
    return tuple(len(x) for x in fs)


def ridge_map(facets):
    rm = defaultdict(list)
    for idx, G in enumerate(facets):
        for i in range(4):
            rm[G[:i] + G[i + 1:]].append((idx, i))
    return rm


def orient(facets):
    """coherent orientation, o=+1 on the first facet. CLAIMS.md: o_G' = -(-1)^(i+j) o_G across a common triangle.
    Returns list of +-1, or None if the complex is not a connected orientable closed pseudomanifold."""
    rm = ridge_map(facets)
    for r, l in rm.items():
        if len(l) != 2:
            return None
    o = [0] * len(facets)
    o[0] = 1
    dq = deque([0])
    adj = defaultdict(list)
    for r, ((a, i), (b, j)) in rm.items():
        adj[a].append((b, i, j)); adj[b].append((a, j, i))
    while dq:
        a = dq.popleft()
        for b, i, j in adj[a]:
            val = -((-1) ** (i + j)) * o[a]
            if o[b] == 0:
                o[b] = val; dq.append(b)
            elif o[b] != val:
                return None
    if 0 in o:
        return None
    return o


def is_2sphere(tris):
    """closed connected surface with Euler characteristic 2"""
    em = defaultdict(int)
    vs = set()
    for t in tris:
        vs.update(t)
        for e in itertools.combinations(t, 2):
            em[e] += 1
    if any(c != 2 for c in em.values()):
        return False
    # connectivity (vertex-wise, plus vertex links are single cycles <=> chi=2 with connected & closed)
    par = {v: v for v in vs}
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for e in em:
        par[find(e[0])] = find(e[1])
    if len({find(v) for v in vs}) != 1:
        return False
    # each vertex link must be one cycle (rules out pinched surfaces)
    for v in vs:
        le = [tuple(x for x in t if x != v) for t in tris if v in t]
        nb = defaultdict(list)
        for a, b in le:
            nb[a].append(b); nb[b].append(a)
        if any(len(x) != 2 for x in nb.values()):
            return False
        start = le[0][0]; seen = {start}; cur = start; prev = None
        while True:
            nx = [x for x in nb[cur] if x != prev]
            nxt = nx[0] if nx else nb[cur][0]
            if nxt == start:
                break
            seen.add(nxt); prev, cur = cur, nxt
        if len(seen) != len(nb):
            return False
    return len(vs) - len(em) + len(tris) == 2


def link(facets, v):
    return [tuple(x for x in G if x != v) for G in facets if v in G]


def is_closed_pm_with_sphere_links(facets, V):
    """every triangle in exactly two facets, strongly connected, orientable, all vertex links 2-spheres, chi=0"""
    if sorted(set(x for G in facets for x in G)) != list(range(V)):
        return False
    if len(set(facets)) != len(facets):
        return False
    if orient(facets) is None:
        return False
    for v in range(V):
        if not is_2sphere(link(facets, v)):
            return False
    f = fvector(facets)
    return f[0] - f[1] + f[2] - f[3] == 0


# ---------------------------------------------------------------- shelling
def verify_shelling(order):
    """order: list of facets (tuples). Checks from the definition: for j>=1, F_j ∩ (F_0 ∪..∪F_{j-1}) is a non-empty
    pure 2-dimensional complex, i.e. every F_i∩F_j (i<j) is contained in some F_k∩F_j (k<j) with |F_k∩F_j| = 3."""
    sets = [frozenset(F) for F in order]
    for j in range(1, len(sets)):
        inter = [sets[i] & sets[j] for i in range(j)]
        big = [x for x in inter if len(x) == 3]
        if not big:
            return False
        for x in inter:
            if not any(x <= y for y in big):
                return False
    return True


def find_shelling(facets, start=0, rng=None, limit=200000):
    """DFS search. R(F) = {x in F : F-x lies in an earlier facet}; F may be added iff R non-empty and R is not a face
    of the earlier complex (then F ∩ earlier = union of the F-x, x in R).  Result must be re-verified by
    verify_shelling (which uses the definition directly)."""
    n = len(facets)
    rm = ridge_map(facets)
    nbr = [[None] * 4 for _ in range(n)]
    for r, l in rm.items():
        (a, i), (b, j) = l
        nbr[a][i] = b; nbr[b][j] = a
    masks = [sum(1 << x for x in G) for G in facets]
    sub = []
    for G in facets:
        s = []
        for k in range(1, 4):
            for c in itertools.combinations(G, k):
                s.append(sum(1 << x for x in c))
        sub.append(s)
    used = [False] * n
    order = []
    steps = [0]

    def rec(faces):
        if len(order) == n:
            return True
        steps[0] += 1
        if steps[0] > limit:
            return False
        cands = []
        seen = set()
        for a in order:
            for b in nbr[a]:
                if not used[b] and b not in seen:
                    seen.add(b)
                    R = 0
                    for i, c in enumerate(nbr[b]):
                        if used[c]:
                            R |= 1 << facets[b][i]
                    if R == masks[b] or R not in faces:
                        cands.append(b)
        if rng:
            rng.shuffle(cands)
        for b in cands:
            used[b] = True; order.append(b)
            if rec(faces | set(sub[b])):
                return True
            used[b] = False; order.pop()
        return False

    used[start] = True; order.append(start)
    if rec(set(sub[start])):
        return [facets[i] for i in order]
    return None


# ---------------------------------------------------------------- integer homology (Smith normal form)
def snf_diag(M):
    """nonzero diagonal of the Smith normal form of an integer matrix (list of rows)"""
    M = [list(r) for r in M]
    m = len(M); n = len(M[0]) if M else 0
    diag = []
    r = 0
    for _ in range(min(m, n)):
        # find pivot of minimal abs value in remaining submatrix
        while True:
            piv = None
            for i in range(r, m):
                for j in range(r, n):
                    if M[i][j] != 0 and (piv is None or abs(M[i][j]) < abs(M[piv[0]][piv[1]])):
                        piv = (i, j)
            if piv is None:
                return diag
            i, j = piv
            M[r], M[i] = M[i], M[r]
            for row in M:
                row[r], row[j] = row[j], row[r]
            p = M[r][r]
            clean = True
            for i in range(r + 1, m):
                q = M[i][r] // p
                if q:
                    for j in range(r, n):
                        M[i][j] -= q * M[r][j]
                if M[i][r] != 0:
                    clean = False
            for j in range(r + 1, n):
                q = M[r][j] // p
                if q:
                    for i in range(r, m):
                        M[i][j] -= q * M[i][r]
                if M[r][j] != 0:
                    clean = False
            if clean:
                # divisibility
                bad = False
                for i in range(r + 1, m):
                    for j in range(r + 1, n):
                        if M[i][j] % p != 0:
                            for jj in range(r, n):
                                M[r][jj] += M[i][jj]
                            bad = True
                            break
                    if bad:
                        break
                if not bad:
                    break
        diag.append(abs(M[r][r]))
        r += 1
    return diag


def homology(facets):
    """integer simplicial homology H_0..H_3 as list of (betti, torsion list)"""
    faces = [sorted({s for G in facets for s in itertools.combinations(G, k)}) for k in range(1, 5)]
    idx = [{s: i for i, s in enumerate(fl)} for fl in faces]
    ranks = [0]; tors = [[]]
    for k in range(1, 4):
        D = [[0] * len(faces[k]) for _ in range(len(faces[k - 1]))]
        for j, s in enumerate(faces[k]):
            for i in range(len(s)):
                D[idx[k - 1][s[:i] + s[i + 1:]]][j] = (-1) ** i
        d = snf_diag(D)
        ranks.append(len(d)); tors.append([x for x in d if x != 1])
    ranks.append(0); tors.append([])
    res = []
    for k in range(4):
        b = len(faces[k]) - ranks[k] - ranks[k + 1]
        if k == 0:
            b = len(faces[0]) - ranks[1]  # unreduced H_0
        res.append((b, tors[k + 1]))
    return res


# ---------------------------------------------------------------- degree quantities, straight from the definition
def coords_signs(C, G, u, dG=None):
    """signs of the coordinates of u in the basis (C_g, g in G) by Cramer; None if some coordinate is 0"""
    rows = [C[g] for g in G]
    if dG is None:
        dG = det4(*rows)
    out = []
    for i in range(4):
        r = rows[:i] + [u] + rows[i + 1:]
        x = det4(*r)
        if x == 0:
            return None
        out.append(sgn(x) * sgn(dG))
    return out


def all_minors_nonzero(C):
    V = len(C)
    return all(det4(*[C[x] for x in S]) != 0 for S in itertools.combinations(range(V), 4))


def nk(facets, o, C, u):
    """(n_0..n_4) at u, or None if u is not generic for some facet"""
    n = [0] * 5
    for G, oG in zip(facets, o):
        dG = det4(*[C[g] for g in G])
        cs = coords_signs(C, G, u, dG)
        if cs is None:
            return None
        n[sum(1 for x in cs if x < 0)] += oG * sgn(dG)
    return tuple(n)


def Mk(facets, o, C, v):
    """(M_0(v)..M_4(v)): facets NOT containing v, k = number of negative coordinates of C_v in basis G"""
    M = [0] * 5
    for G, oG in zip(facets, o):
        if v in G:
            continue
        dG = det4(*[C[g] for g in G])
        cs = coords_signs(C, G, C[v], dG)
        assert cs is not None
        M[sum(1 for x in cs if x < 0)] += oG * sgn(dG)
    return tuple(M)


def link_nk(facets, o, C, v, w):
    """n_k of the link map of v, computed in R^4/R.C_v WITHOUT choosing coordinates on the quotient:
    for a facet G = v + tau, the coordinates of (w mod C_v) in the basis (C_t mod C_v, t in tau) are the tau-coordinates
    of w in the basis C_G.  Sign of the link facet: s_G = o_G sign det C_G (orientation induced from K).
    Returns (n_0..n_3) of the link at w-bar, or None if not generic."""
    n = [0] * 4
    for G, oG in zip(facets, o):
        if v not in G:
            continue
        dG = det4(*[C[g] for g in G])
        cs = coords_signs(C, G, w, dG)
        if cs is None:
            return None
        p = G.index(v)
        cs = cs[:p] + cs[p + 1:]
        n[sum(1 for x in cs if x < 0)] += oG * sgn(dG)
    return tuple(n)


def rand_map(V, rng, lo=-30, hi=30):
    while True:
        C = [[rng.randint(lo, hi) for _ in range(4)] for _ in range(V)]
        if all_minors_nonzero(C):
            return C


def rand_u(rng, lo=-1000, hi=1000):
    return [rng.randint(lo, hi) for _ in range(4)]


# ---------------------------------------------------------------- 3-dimensional version (for the link theorem tests)
def orient2(tris):
    """coherent orientation of a closed surface given by sorted triples; o=+1 on first"""
    em = defaultdict(list)
    for idx, t in enumerate(tris):
        for i in range(3):
            em[t[:i] + t[i + 1:]].append((idx, i))
    o = [0] * len(tris); o[0] = 1
    adj = defaultdict(list)
    for e, l in em.items():
        if len(l) != 2:
            return None
        (a, i), (b, j) = l
        adj[a].append((b, i, j)); adj[b].append((a, j, i))
    dq = deque([0])
    while dq:
        a = dq.popleft()
        for b, i, j in adj[a]:
            val = -((-1) ** (i + j)) * o[a]
            if o[b] == 0:
                o[b] = val; dq.append(b)
            elif o[b] != val:
                return None
    return None if 0 in o else o


def nk3(tris, o, C, u):
    n = [0] * 4
    for T, oT in zip(tris, o):
        rows = [C[t] for t in T]
        dT = det3(*rows)
        k = 0
        for i in range(3):
            r = rows[:i] + [u] + rows[i + 1:]
            x = det3(*r)
            if x == 0 or dT == 0:
                return None
            if sgn(x) * sgn(dT) < 0:
                k += 1
        n[k] += oT * sgn(dT)
    return tuple(n)
