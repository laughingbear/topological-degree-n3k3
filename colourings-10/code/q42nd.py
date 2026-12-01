# Question 42, non-degenerate form, 10 vertices: re-verify each non-degenerate colouring of nonzero degree and run the
# non-polytopality test.   python3 q42nd.py spheres10.json.gz nd_candidates.txt
import sys, os, json, gzip
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from polysat import polytopal_sat
from common import orient, degrees
L = json.load(gzip.open(sys.argv[1])); res = []
for line in open(sys.argv[2]):
    if not line.strip(): continue
    i, d, col = line.split(); i = int(i); d = int(d); col = [int(c) for c in col]
    F = [tuple(sorted(f)) for f in L[i]]; eps = orient(F); per = degrees(F, eps, col)
    assert len(set(per)) == 1 and abs(per[0]) == d and all(len({col[v] for v in f}) == 4 for f in F)
    unsat = polytopal_sat(10, [(f, eps[f]) for f in F]) is None; res.append((i, d, unsat))
    if unsat: print(f'  polysat UNSAT (certified non-polytopal): sphere {i}, colouring {"".join(map(str, col))}, degree {d}', flush=True)
print('candidates', len(res), '| polysat UNSAT:', sum(r[2] for r in res))
