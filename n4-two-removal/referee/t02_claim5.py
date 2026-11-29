"""Rule 3: exact evaluation of data/map_*.json with the referee's code only."""
import sys, json, glob, os
sys.path.insert(0, '/home/claude/referee')
from ref_core import *
D = sys.argv[1]
for f in sorted(glob.glob(os.path.join(D, 'map_*.json'))):
    C = [tuple(int(x) for x in v) for v in json.load(open(f))]
    V = len(C); b = (V - 3) // 2
    ok = all_minors_nonzero(C)
    # degree by M4 at every vertex and by two generic u
    ms = {M4(C, V, tuple(range(V)), v) for v in range(V)}
    ms.add(deg_u(C, V, tuple(range(V)), (1234577, -7654321, 3141593, 2718281)))
    assert len(ms) == 1
    d, c, a = costs(C)
    L = lk_anti(C, list(range(V)), [list(range(V))])
    pc = pair_costs(C)
    print("==", os.path.basename(f))
    print("  V=%d b=%d minors_nonzero=%s deg=%d (lk/2=%s)" % (V, b, ok, d, L / 2))
    print("  c =", c, " max|c|=", max(map(abs, c)))
    print("  a =", a, " sum=%d  V(V-3)/2=%d  max a - b = %d  min a - b = %d" % (sum(a), V * (V - 3) // 2, max(a) - b, min(a) - b))
    print("  min over ALL pairs cost - b =", min(pc.values()) - b, " max over all pairs cost =", max(pc.values()))
    jm = [j for j in range(V) if c[j] == min(c)]
    print("  min-cost vertices:", jm, " (a_{j-1}, a_j) for them:", [(a[j - 1], a[j]) for j in jm])
    for W in (2, 3, 4):
        bad = [j for j in range(V) if all(a[(j + t) % V] > b for t in range(W))]
        print("  windows of %d consecutive pairs all > b start at:" % W, bad)
