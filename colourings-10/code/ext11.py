# 11-vertex spheres near the best 10-vertex ones (facet subdivisions; plus all bistellar flips of those for the five
# spheres with max >= 5), written for census.c.   python3 ext11.py spheres10.json.gz c10a.txt.gz c10b.txt.gz OUT
import json, gzip, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spheres import flips, canon
from common import write_txt
L = json.load(gzip.open(sys.argv[1])); rows = [l.split() for fn in sys.argv[2:4] for l in gzip.open(fn, 'rt')]
top = [int(r[0]) for r in rows if int(r[2]) >= 5]; four = [int(r[0]) for r in rows if int(r[2]) == 4][:200]
seen = set(); out = []
def add(F):
    c = canon(F, 11)
    if c not in seen: seen.add(c); out.append([tuple(f) for f in c])
for s in top + four:
    F = [tuple(sorted(f)) for f in L[s]]
    for f in F:
        G = [g for g in F if g != f] + [tuple(sorted([x for x in f if x != y] + [10])) for y in f]; add(G)
        if s in top:
            for H in flips(G): add([tuple(sorted(h)) for h in H])
print('distinct 11-vertex spheres:', len(out)); write_txt(out, sys.argv[4])
