"""Rule 2, interval argument: along straight rational paths between integer maps, exact degree at N+1 sample points.
Checks (i) deg changes only where a FACET minor changes sign, (ii) |change| <= number of facet minors that changed sign
between consecutive samples, and reports the set of degrees met on paths from a high-degree map to its mirror image."""
import sys, json, glob, random
sys.path.insert(0, '/home/claude/referee')
from ref_core import *
DATA = sys.argv[1]
rng = random.Random(99)
def path_check(A, B, N):
    V = len(A); F = facets_of(tuple(range(V)))
    prev = None; seen = set(); maxstep = 0; viol = 0; single_flip_steps = []
    for k in range(N + 1):
        C = [tuple((N - k) * a + k * b for a, b in zip(A[i], B[i])) for i in range(V)]
        fs = [sgn(det4(*(C[g] for g in G))) for G in F]
        if 0 in fs: continue
        try:
            d = deg_u(C, V, tuple(range(V)), (10**9 + 7, -(10**9 + 9), 998244353, 10**9 + 21))
        except (ValueError, AssertionError):
            continue
        seen.add(d)
        if prev is not None:
            flips = sum(1 for x, y in zip(prev[1], fs) if x != y)
            step = abs(d - prev[0]); maxstep = max(maxstep, step)
            if step > flips: viol += 1
            if flips == 1: single_flip_steps.append(step)
        prev = (d, fs)
    return seen, maxstep, viol, single_flip_steps
for f in sorted(glob.glob(DATA + '/map_*.json')):
    A = [tuple(int(x) for x in v) for v in json.load(open(f))]
    V = len(A); d = deg(A)
    mirror = [(-v[0],) + v[1:] for v in A]
    mid = rand_map(V, 800, rng)
    allseen = set(); viol = 0; ms = 0; sf = []
    for X, Y in ((A, mid), (mid, mirror)):
        s, m, v, sfl = path_check(X, Y, 3000)
        allseen |= s; viol += v; ms = max(ms, m); sf += sfl
    full = set(range(-d, d + 1)) <= allseen
    print("%s: deg %d, mirror %d; degrees met on path map -> random -> mirror: %s; every value in [-d,d] met: %s; "
          "violations of |step| <= #facet-minor flips: %d; steps at single flips: %s" % (
              f.split('/')[-1], d, deg(mirror), sorted(allseen), full, viol, sorted(set(sf))), flush=True)
