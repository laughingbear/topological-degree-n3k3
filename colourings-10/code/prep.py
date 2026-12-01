# Validate the 10-vertex sphere list and write it (with orientations) for census.c.   python3 prep.py DATA OUT
import gzip, json, itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import orient, links_ok, write_txt
from collections import Counter
L = json.load(gzip.open(sys.argv[1])); seen = set(); fc = Counter()
for F in L:
    F = [tuple(sorted(f)) for f in F]; key = tuple(sorted(F)); assert key not in seen; seen.add(key)
    E = {e for f in F for e in itertools.combinations(f, 2)}; T = {t for f in F for t in itertools.combinations(f, 3)}
    assert {v for f in F for v in f} == set(range(10)) and 10 - len(E) + len(T) - len(F) == 0 and links_ok(F, 10)
    orient(F); fc[len(F)] += 1
print('spheres', len(L), '| distinct labelled lists, closed orientable pseudomanifolds, chi = 0, vertex links 2-spheres')
print('facet counts:', sorted(fc.items()))
write_txt(L, sys.argv[2])
