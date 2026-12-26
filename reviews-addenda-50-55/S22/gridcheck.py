#!/usr/bin/env python3
# S22: own exact checker (integers only) for certificates of the grid pattern G_{K,M}
# (triangles t(j,k) = a_(j-k) b_j c_k, 1<=j<=K, 1<=k<=M) as 2-faces of a convex 4-polytope.
# Reads only the certificate file. Written by S22, independent of S16's code.
import sys, itertools

def det(rows):
    # exact integer determinant by Bareiss fraction-free elimination
    M = [list(r) for r in rows]
    n = len(M); sign = 1; prev = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r; break
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]; sign = -sign
        for r in range(i+1, n):
            for c in range(i+1, n):
                M[r][c] = (M[r][c]*M[i][i] - M[r][i]*M[i][c]) // prev
            M[r][i] = 0
        prev = M[i][i]
    return sign*M[n-1][n-1]

def rank(rows):
    from fractions import Fraction
    M = [[Fraction(x) for x in r] for r in rows]
    rk = 0; ncol = len(M[0])
    for c in range(ncol):
        piv = None
        for r in range(rk, len(M)):
            if M[r][c] != 0: piv = r; break
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]/M[rk][c]
                M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

def dot(u, v): return sum(a*b for a, b in zip(u, v))

def parse(fn):
    pts = {}; order = []; funcs = []; half = None; sec = None
    for line in open(fn):
        s = line.split()
        if not s or s[0].startswith('#'): continue
        if s[0] in ('POINTS', 'FUNCTIONALS', 'HALFSPACE'): sec = s[0]; continue
        if sec == 'POINTS':
            pts[s[0]] = tuple(int(x) for x in s[1:]); order.append(s[0])
            assert len(s) == 6
        elif sec == 'FUNCTIONALS':
            funcs.append((tuple(s[:3]), tuple(int(x) for x in s[3:])))
            assert len(s) == 8
        elif sec == 'HALFSPACE':
            half = tuple(int(x) for x in s); assert len(s) == 5
    return pts, order, funcs, half

def main(fn, K, M):
    out = []
    pts, order, funcs, half = parse(fn)
    assert len(order) == len(set(order)), "repeated label"
    # --- 1. labels and renaming.  Question labels: a_i (1-M <= i <= K-1), b_j, c_k.
    # S16 file convention: file 'a<x>' = question a_(-x); file 'c<-k>' = question c_k; b unchanged.
    def ren(lab):
        t, n = lab[0], int(lab[1:])
        if t == 'a': return ('a', -n)
        if t == 'b': return ('b', n)
        if t == 'c': return ('c', -n)
        raise ValueError(lab)
    qlab = {lab: ren(lab) for lab in order}
    want = {('a', i) for i in range(1-M, K)} | {('b', j) for j in range(1, K+1)} | {('c', k) for k in range(1, M+1)}
    ok_labels = set(qlab.values()) == want and len(qlab) == len(want)
    out.append(f"labels: {len(order)} points, expected 2(K+M)-1 = {2*(K+M)-1}; renamed set == question's corner set: {ok_labels}")
    inv = {v: k for k, v in qlab.items()}
    grid = [(inv[('a', j-k)], inv[('b', j)], inv[('c', k)]) for j in range(1, K+1) for k in range(1, M+1)]
    filetri = [f[0] for f in funcs]
    ok_tris = sorted(map(frozenset, grid)) == sorted(map(frozenset, filetri)) and len(set(map(frozenset, filetri))) == len(filetri)
    out.append(f"triangles: file lists {len(filetri)}, grid has K*M = {K*M}; same set after renaming: {ok_tris}")
    share = max(len(set(s) & set(t)) for s, t in itertools.combinations(grid, 2))
    out.append(f"max number of common corners of two grid triangles: {share} (must be <= 1)")
    # also directly from the definition: in G, a pair of corners lies in at most one triangle
    pairs = {}
    for t in grid:
        for e in itertools.combinations(sorted(t), 2):
            pairs[e] = pairs.get(e, 0) + 1
    out.append(f"max triangles through one pair of corners: {max(pairs.values())}")
    # distinct vectors, also not positive multiples of each other (checked by rank 2 below)
    P = [pts[l] for l in order]; n = len(P)
    distinct_rays = all(rank([P[i], P[j]]) == 2 for i, j in itertools.combinations(range(n), 2))
    out.append(f"all pairs of vectors linearly independent (distinct points): {distinct_rays}")
    # --- 2. affine chart
    hv = [dot(half, p) for p in P]
    out.append(f"half-space functional positive on all vectors: {all(v > 0 for v in hv)} (min value {min(hv)})")
    # --- 3. all 5x5 determinants (general position)
    D = {}
    for S in itertools.combinations(range(n), 5):
        D[S] = det([P[i] for i in S])
    zero = sum(1 for v in D.values() if v == 0)
    out.append(f"5x5 determinants: {len(D)}, zero: {zero}  (general position iff 0)")
    def sdet(seq):
        # det of P[seq] in the given order via the sorted table; seq distinct
        s = sorted(seq); perm = [s.index(x) for x in seq]
        inv_ = sum(1 for a, b in itertools.combinations(range(5), 2) if perm[a] > perm[b])
        v = D[tuple(s)]
        return -v if inv_ % 2 else v
    # --- 4a. given functionals
    idx = {l: i for i, l in enumerate(order)}
    good_f = 0
    for (tri, y) in funcs:
        T = {idx[l] for l in tri}
        vals = [dot(y, P[i]) for i in range(n)]
        if all(vals[i] == 0 for i in T) and all(vals[i] > 0 for i in range(n) if i not in T):
            good_f += 1
    out.append(f"given functionals: {good_f} of {len(funcs)} are 0 on the triangle and > 0 on all other vectors")
    # --- 4b. own LP-free face test from the points alone (2D quotient by span of the triangle):
    # T is an exposed face iff the images w_x in R^5/span(T) (2-dim) lie in an open half-plane;
    # with no w_x = 0 and no two parallel (det(T,x,y) != 0) this holds iff some x has det(T,x,y) of one fixed sign for all y != x.
    def is_face(T):
        T = list(T); others = [i for i in range(n) if i not in T]
        for x in others:
            sg = set()
            for yv in others:
                if yv == x: continue
                d = sdet(T + [x, yv])
                if d == 0: return None
                sg.add(d > 0)
            if len(sg) == 1: return True
        return False
    gf = [is_face([idx[l] for l in t]) for t in grid]
    out.append(f"own quotient test: grid triangles that are 2-faces: {sum(1 for g in gf if g)} of {len(grid)}; undecided {sum(1 for g in gf if g is None)}")
    # non-collinear corners (rank 3) for each grid triangle
    out.append(f"grid triangles with 3 independent corner vectors: {sum(1 for t in grid if rank([P[idx[l]] for l in t]) == 3)}")
    # --- 5. facets (simplicial by general position): 4-sets with all other vectors on one side
    facets = []
    for Q in itertools.combinations(range(n), 4):
        sg = set()
        for x in range(n):
            if x in Q: continue
            sg.add(sdet(list(Q) + [x]) > 0)
            if len(sg) == 2: break
        if len(sg) == 1: facets.append(Q)
    verts = set(i for Q in facets for i in Q)
    out.append(f"facets: {len(facets)}; vertices (points in some facet): {len(verts)} of {n}")
    # f-vector check: edges/triangles of the boundary complex
    edges = set(); tris = set()
    for Q in facets:
        for e in itertools.combinations(Q, 2): edges.add(e)
        for t in itertools.combinations(Q, 3): tris.add(t)
    F, E, T2 = len(facets), len(edges), len(tris)
    out.append(f"f-vector (V,E,T,F) = ({len(verts)},{E},{T2},{F}); Euler V-E+T-F = {len(verts)-E+T2-F} (must be 0); 2T = 4F: {2*T2 == 4*F}")
    # grid triangles among the triangles of the facets (cross-check of facehood)
    gin = sum(1 for t in grid if tuple(sorted(idx[l] for l in t)) in tris)
    out.append(f"grid triangles that are triangles of the facet complex: {gin} of {len(grid)}")
    # edge degrees
    deg = {}
    for Q in facets:
        for e in itertools.combinations(Q, 2): deg[e] = deg.get(e, 0) + 1
    gedges = {}
    for t in grid:
        for e in itertools.combinations(sorted(idx[l] for l in t), 2):
            gedges[e] = deg.get(e, 0)
    hist = {}
    for v in gedges.values(): hist[v] = hist.get(v, 0) + 1
    out.append(f"grid edges: {len(gedges)}; degrees (facets at the edge) histogram: {dict(sorted(hist.items()))}")
    allhist = {}
    for v in deg.values(): allhist[v] = allhist.get(v, 0) + 1
    out.append(f"all edges: {E} of C(V,2) = {n*(n-1)//2}; degree histogram: {dict(sorted(allhist.items()))}")
    # lowness of each grid triangle: max degree of its three edges
    mx = []
    for t in grid:
        es = list(itertools.combinations(sorted(idx[l] for l in t), 2))
        mx.append(max(deg.get(e, 0) for e in es))
    mh = {}
    for v in mx: mh[v] = mh.get(v, 0) + 1
    out.append(f"grid triangles by largest edge degree: {dict(sorted(mh.items()))}")
    return out

if __name__ == '__main__':
    fn, K, M = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for line in main(fn, K, M): print(line)
