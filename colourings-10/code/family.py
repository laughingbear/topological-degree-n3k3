# Non-polytopal spheres with maps of every degree, built by facet subdivisions only.
#   python3 family.py spheres10.json.gz q42_nonpolytopal_degree2_V8.json MAXP DMAX
# Seeds: (a) the two non-polytopal 8-vertex spheres with degree-2 colourings (degenerate maps); (b) the 10-vertex census
# spheres 107236, 107427, 101272 with non-degenerate colourings of degree 2, 2, 4.  After every step: degree on all five
# targets, vertex links, non-degeneracy (b); polysat where V <= MAXP.
import sys, os, json, gzip
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from polysat import polytopal_sat
from common import orient, degrees, signed, subdivide, plus_one, links_ok
L = json.load(gzip.open(sys.argv[1])); V8 = json.load(open(sys.argv[2])); MAXP = int(sys.argv[3]); DMAX = int(sys.argv[4])
seeds = [(f"8-vertex census #{e['census_index']}", [tuple(f) for f in e['facets']], list(e['colouring']), False) for e in V8]
seeds += [(f'10-vertex census #{i}', [tuple(sorted(f)) for f in L[i]], [int(c) for c in s], True)
          for i, s in ((107236, '0012344321'), (107427, '0012344231'), (101272, '0012343421'))]
def cert(F, col):
    if len(col) > MAXP: return ''
    eps = orient(F); return ' polysat ' + ('UNSAT' if polytopal_sat(len(col), [(f, eps[f]) for f in F]) is None else 'SAT')
for name, F, col, nd in seeds:
    print(name)
    if nd:   # degree - 1 by one subdivision of a majority facet
        eps = orient(F); s = signed(F, eps, col); d0 = degrees(F, eps, col)[0]; sg = 1 if d0 > 0 else -1
        G, c = subdivide(F, col, next(f for f in F if s[f] == sg)); e = orient(G); per = degrees(G, e, c)
        assert len(set(per)) == 1 and all(len({c[v] for v in f}) == 4 for f in G) and links_ok(G, len(c))
        print(f'   (majority subdivision) V={len(c):2d} degree {abs(per[0])}' + cert(G, c))
    while True:
        eps = orient(F); per = degrees(F, eps, col); d = abs(per[0])
        assert len(set(per)) == 1 and links_ok(F, len(col))
        if nd: assert all(len({col[v] for v in f}) == 4 for f in F)
        print(f'   V={len(col):2d} facets={len(F)} degree {d} on all 5 targets' + (' non-degenerate' if nd else '') + cert(F, col), flush=True)
        if d >= DMAX: break
        F, col, how = plus_one(F, col)
