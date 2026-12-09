# The 12-vertex degree-7 example: among the 11-vertex spheres of ext11.txt whose best NON-DEGENERATE colouring (census
# output e11.txt) has degree 6, find one with a facet of the minority sign and apply Wang's move.
#   python3 v12.py ext11.txt e11.txt
# Exits with a nonzero status unless it finds a 12-vertex sphere with a facet-injective map of degree 7 on all five targets
# and sphere links.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import orient, degrees, signed, subdivide, links_ok
lines = open(sys.argv[1]).read().split('\n')[1:]
for row in (l.split() for l in open(sys.argv[2])):
    if int(row[3]) != 6: continue
    i = int(row[0]); t = list(map(int, lines[i].split())); F = [tuple(t[1 + 5*k: 5 + 5*k]) for k in range(t[0])]
    col = [int(c) for c in row[7][2:]]; eps = orient(F); s = signed(F, eps, col); d = degrees(F, eps, col)[0]; sg = 1 if d > 0 else -1
    m = [f for f in F if s[f] == -sg]
    print(f'11-vertex sphere {i}: non-degenerate degree {abs(d)}, minority facets {len(m)}')
    if m:
        G, c = subdivide(F, col, m[0]); e = orient(G); per = degrees(G, e, c)
        print(f'  after Wang move: V={len(c)} non-degenerate={all(len({c[v] for v in f}) == 4 for f in G)} links ok={links_ok(G, len(c))} degree per target {per}')
        print(f'  facets {G}\n  colouring {c}')
        if not (len(c) == 12 and all(len({c[v] for v in f}) == 4 for f in G) and links_ok(G, len(c)) and set(per) in ({7}, {-7})):
            sys.exit('FAIL: the 12-vertex example does not have the expected properties')
        break
else:
    sys.exit('FAIL: no 12-vertex degree-7 example found')
