# B193 claim 3: triangulations of a convex k-gon, the side-sign counting test (own code, from the statement).
from itertools import combinations, product
import sys

def triangulations(vs):
    """all triangulations of convex polygon with vertex list vs (in cyclic order): list of frozensets of triangles"""
    if len(vs) < 3: return [frozenset()]
    if len(vs) == 3: return [frozenset([tuple(sorted(vs))])]
    a, b = vs[0], vs[-1]; out = []
    for i in range(1, len(vs)-1):
        c = vs[i]
        for L in triangulations(vs[:i+1]):
            for R in triangulations(vs[i:]):
                out.append(L | R | {tuple(sorted((a, c, b)))})
    return out

def dihedral(k):
    maps = []
    for r in range(k):
        maps.append(lambda x, r=r: (x + r) % k)
        maps.append(lambda x, r=r: (r - x) % k)
    return maps

def canon(tr, k):
    best = None
    for g in dihedral(k):
        img = tuple(sorted(tuple(sorted(g(x) for x in t)) for t in tr))
        if best is None or img < best: best = img
    return best

def shape(tr, k):
    cnt = [sum(1 for t in tr if x in t) for x in range(k)]
    best = None
    for r in range(k):
        for s in (cnt[r:] + cnt[:r], (cnt[r:] + cnt[:r])[::-1]):
            s = tuple(s)
            if best is None or s < best: best = s
    return best

def sides(t):
    x, y, z = t  # sorted = ccw order on the polygon labelled 0..k-1 ccw
    return [(x, y), (y, z), (z, x)]

def is_border(e, k):
    a, b = e
    return (b - a) % k == 1 or (a - b) % k == 1

def counting_test(tr, k):
    """exists assignment: border sides +, each diagonal negative in exactly one of its two triangles,
    each triangle has 0, 2 or 3 negative sides. Returns list of (a,b) = (#tri with 2 neg, #tri with 3 neg) that occur."""
    diags = sorted(set(tuple(sorted(e)) for t in tr for e in sides(t) if not is_border(e, k)))
    assert len(diags) == k - 3
    tris_of = {d: [t for t in tr if set(d) <= set(t)] for d in diags}
    assert all(len(v) == 2 for v in tris_of.values())
    found = set()
    for choice in product((0, 1), repeat=len(diags)):
        negc = {t: 0 for t in tr}
        for d, c in zip(diags, choice): negc[tris_of[d][c]] += 1
        if all(n in (0, 2, 3) for n in negc.values()):
            a = sum(1 for n in negc.values() if n == 2); b = sum(1 for n in negc.values() if n == 3)
            assert 2*a + 3*b == k - 3
            found.add((a, b))
    return found

if __name__ == '__main__':
    for k in range(4, 12):
        trs = triangulations(list(range(k)))
        classes = {}
        for tr in trs: classes.setdefault(canon(tr, k), tr)
        passing = []
        for c, tr in classes.items():
            f = counting_test(tr, k)
            if f: passing.append((shape(tr, k), sorted(f)))
        print('k', k, 'triangulations', len(trs), 'classes', len(classes), 'pass counting test', len(passing))
        if k <= 8:
            for s, f in sorted(passing): print('   pass', s, '(a,b) =', f)
            fails = sorted(shape(tr, k) for c, tr in classes.items() if not counting_test(tr, k))
            for s in fails: print('   fail', s)
