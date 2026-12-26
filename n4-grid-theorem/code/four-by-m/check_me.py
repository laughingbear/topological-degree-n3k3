# Independent exact face checker (window B coordinator, written without looking at check2.py / mycheck.py).
# Input: a file with lines "label x1 x2 x3 x4 x5" (integers) after a line POINTS, and a triangle list given either as
# "label label label ..." lines after FUNCTIONALS (only the 3 labels are used; the functional itself is ignored) or by a pattern.
# Test of a triangle t = {u,v,w}: the vectors must be linearly independent; take two integer functionals f1, f2 spanning the
# annihilator of span(u,v,w); map every other vector p to (f1(p), f2(p)) in Z^2; t is a face of the cone iff these images are
# non-zero and lie in an open half-plane (A3 Lemma 0). Pure integer arithmetic.
import sys
from fractions import Fraction
from itertools import combinations

def read(fn):
    pts = {}; tris = []; mode = None
    for line in open(fn):
        s = line.split()
        if not s or s[0].startswith('#'): continue
        if s[0] in ('POINTS', 'FUNCTIONALS', 'HALFSPACE', 'TRIANGLES'): mode = s[0]; continue
        if mode == 'POINTS': pts[s[0]] = [int(x) for x in s[1:6]]
        elif mode in ('FUNCTIONALS', 'TRIANGLES'): tris.append(tuple(s[:3]))
        elif mode == 'HALFSPACE': read.h = [int(x) for x in s[:5]]
    return pts, tris

def nullspace_int(rows, n=5):
    # exact rational row reduction; returns integer basis of {y : rows . y = 0}
    M = [[Fraction(x) for x in r] for r in rows]
    piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        y = [Fraction(0)] * n; y[fc] = Fraction(1)
        for i, pc in enumerate(piv): y[pc] = -M[i][fc]
        from math import lcm
        L = 1
        for x in y: L = lcm(L, x.denominator)
        basis.append([int(x * L) for x in y])
    return basis, len(piv)

def is_face(pts, t):
    rows = [pts[l] for l in t]
    basis, rank = nullspace_int(rows)
    if rank < 3: return False, 'dependent corners'
    f1, f2 = basis
    W = []
    for l, p in pts.items():
        if l in t: continue
        w = (sum(a * b for a, b in zip(f1, p)), sum(a * b for a, b in zip(f2, p)))
        if w == (0, 0): return False, 'point %s in the span of the triangle' % l
        W.append(w)
    for wi in W:   # wi = first ray counterclockwise; every other ray within [0, pi)
        ok = True
        for wl in W:
            cr = wi[0] * wl[1] - wi[1] * wl[0]
            if cr > 0: continue
            if cr == 0 and wi[0] * wl[0] + wi[1] * wl[1] > 0: continue
            ok = False; break
        if ok: return True, ''
    return False, 'not in an open half-plane'

if __name__ == '__main__':
    read.h = None
    pts, tris = read(sys.argv[1])
    bad = 0
    if read.h is None: print('no HALFSPACE line: open half-space NOT checked'); bad += 1
    elif not all(sum(a*b for a,b in zip(read.h,p)) > 0 for p in pts.values()): print('HALFSPACE fails'); bad += 1
    for t in tris:
        ok, why = is_face(pts, t)
        if not ok: bad += 1; print('NOT A FACE', t, why)
    # edge-disjointness
    pairs = {}
    for t in tris:
        for e in combinations(sorted(t), 2):
            if e in pairs: print('PAIR USED TWICE', e, pairs[e], t); bad += 1
            pairs[e] = t
    print(sys.argv[1], ':', len(pts), 'points,', len(tris), 'triangles,', 'ALL FACES, EDGE-DISJOINT' if bad == 0 else '%d problems' % bad)
