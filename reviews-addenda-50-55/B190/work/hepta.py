# Check: for a pair vu|xyz, vw|xyz' (share x,y), the 7 corners are in cyclic position u z z' w x v y (some naming of x,y),
# i.e. every 6 of them have the Radon split that alternates around this heptagon.
import geo, comb
from itertools import combinations
def split(chi, six):
    s = sorted(six); sg = {}
    for i in range(6): sg[s[i]] = (-1)**(i+1) * chi[tuple(s[:i]+s[i+1:])]
    return frozenset(frozenset(e for e in s if sg[e] == g) for g in (1, -1))
def alt(order, drop):
    o = [e for e in order if e != drop]
    return frozenset([frozenset(o[0::2]), frozenset(o[1::2])])
ok = 0; bad = 0
for ln in open('../data/neighborly10_4inscribed.txt'):
    _, P = geo.parse_fraclist(ln); chi = geo.chirotope(P); r = comb.analyse(geo.facets(chi, 10), 10); d3 = r['d3']
    key = lambda a, b: (min(a, b), max(a, b))
    for v in range(10):
        nb = [q for q in range(10) if q != v and key(v, q) in d3]
        for u, w in combinations(nb, 2):
            L1, L2 = d3[key(v, u)], d3[key(v, w)]
            if len(L1 & L2) != 2: continue
            x, y = sorted(L1 & L2); z, = L1 - L2; zp, = L2 - L1
            good = False
            for X, Y in ((x, y), (y, x)):
                order = [u, z, zp, w, X, v, Y]
                if all(split(chi, set(order) - {e}) == alt(order, e) for e in order): good = True
            ok += good; bad += (not good)
print('share-2 pairs in heptagon position u z z\' w x v y:', ok, 'not:', bad)
