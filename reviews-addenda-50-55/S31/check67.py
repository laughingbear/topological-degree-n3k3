# S31: own exact check (integers only) of a grid certificate: triangles t(j,k) = a_(j-k) b_j c_k
# as 2-faces of the convex hull of points given as integer vectors in R^5 (rays) with a chart functional.
# Usage: python3 -I check67.py FILE K M      (K rows b_1..b_K, M columns c_1..c_M)
import sys, itertools

def det(rows):
    # Bareiss fraction-free determinant, exact integers
    a = [list(r) for r in rows]; n = len(a); sign = 1; prev = 1
    for i in range(n - 1):
        if a[i][i] == 0:
            for r in range(i + 1, n):
                if a[r][i] != 0:
                    a[i], a[r] = a[r], a[i]; sign = -sign; break
            else:
                return 0
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                a[r][c] = (a[r][c] * a[i][i] - a[r][i] * a[i][c]) // prev
        prev = a[i][i]
    return sign * a[n - 1][n - 1]

def nullspace_int(rows, n):
    # integer basis of {y : r.y = 0 for r in rows}, by exact elimination with Fractions -> scaled to integers
    from fractions import Fraction
    from math import lcm
    A = [[Fraction(x) for x in r] for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]; basis = []
    for fc in free:
        y = [Fraction(0)] * n; y[fc] = Fraction(1)
        for i, pc in enumerate(piv): y[pc] = -A[i][fc]
        L = lcm(*[x.denominator for x in y]); basis.append([int(x * L) for x in y])
    return basis

dot = lambda u, v: sum(x * y for x, y in zip(u, v))

def main(fn, K, M):
    lines = [l.split() for l in open(fn) if l.strip() and not l.startswith('#')]
    sec = None; P = {}; F = []; H = None; order = []
    for t in lines:
        if t[0] in ('POINTS', 'FUNCTIONALS', 'HALFSPACE'): sec = t[0]; continue
        if sec == 'POINTS':
            assert len(t) == 6 and t[0] not in P; P[t[0]] = [int(x) for x in t[1:]]; order.append(t[0])
        elif sec == 'FUNCTIONALS':
            assert len(t) == 8; F.append((tuple(t[:3]), [int(x) for x in t[3:]]))
        elif sec == 'HALFSPACE':
            assert H is None and len(t) == 5; H = [int(x) for x in t]
    ok = True
    def rep(name, good, extra=''):
        nonlocal ok; ok &= good; print(('PASS ' if good else 'FAIL ') + name + (' ' + extra if extra else ''))
    # grid in the question's convention, then the renaming into the file's labels
    grid = [(('a', j - k), ('b', j), ('c', k)) for j in range(1, K + 1) for k in range(1, M + 1)]
    corners = {x for t in grid for x in t}
    ren = lambda x: {'a': 'a%d' % (-x[1]), 'b': 'b%d' % x[1], 'c': 'c%d' % (-x[1])}[x[0]]
    renset = {ren(x) for x in corners}
    rep('renaming injective', len(renset) == len(corners))
    rep('labels = corners of G_(%d,%d) (%d)' % (K, M, len(corners)), renset == set(P), str(len(P)))
    gridT = {frozenset(ren(x) for x in t) for t in grid}
    fileT = [frozenset(t) for t, _ in F]
    rep('file triangles = the %d grid cells' % len(grid), len(fileT) == len(set(fileT)) == len(grid) and set(fileT) == gridT)
    pairs = {}
    for t in gridT:
        for e in itertools.combinations(sorted(t), 2): pairs[e] = pairs.get(e, 0) + 1
    rep('edge-disjoint (each pair of corners in <= 1 triangle)', max(pairs.values()) == 1, '%d edges' % len(pairs))
    names = sorted(P); vec = [P[v] for v in names]; n = len(names)
    rep('chart h.p > 0', all(dot(H, p) > 0 for p in vec), 'min %d' % min(dot(H, p) for p in vec))
    nz = 0; tot = 0
    for S in itertools.combinations(range(n), 5):
        tot += 1; nz += det([vec[i] for i in S]) != 0
    rep('all 5x5 determinants non-zero', nz == tot, '%d of %d' % (nz, tot))
    # (A) given functionals
    good = 0; worst = None
    for t, y in F:
        vals = {v: dot(y, P[v]) for v in names}
        if all(vals[v] == 0 for v in t) and all(vals[v] > 0 for v in names if v not in t): good += 1
    rep('(A) given functionals: 0 on corners, > 0 on the others', good == len(grid), '%d/%d' % (good, len(grid)))
    # (B) from the points alone: quotient R^5/span(T), open half-plane test
    goodB = 0
    for t in gridT:
        T = [P[v] for v in sorted(t)]
        U = nullspace_int(T, 5)
        if len(U) != 2: continue  # corners dependent
        q = [(dot(U[0], P[v]), dot(U[1], P[v])) for v in names if v not in t]
        if any(x == (0, 0) for x in q): continue
        cr = lambda u, w: u[0] * w[1] - u[1] * w[0]
        if any(all(cr(qi, qj) > 0 or (cr(qi, qj) == 0 and dot(qi, qj) > 0) for qj in q) for qi in q): goodB += 1
    rep('(B) points alone: corners independent and others in an open half-plane of the quotient', goodB == len(grid), '%d/%d' % (goodB, len(grid)))
    # control on the same test: how many of all C(n,3) triples pass (B)
    # vertices: each label is a corner of a face (so a vertex); and no label proportional to another
    rep('every label is a corner of a grid triangle', set().union(*gridT) == set(P))
    print('ALL PASS' if ok else 'SOME FAIL')
    return P, gridT, names

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
