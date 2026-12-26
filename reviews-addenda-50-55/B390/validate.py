# Check 2(i): brute force on random exact polygons.  EXACT (fractions).
import sys, random, time
from itertools import combinations
from fractions import Fraction as Fr
from lib import *

rng = random.Random(390)
t0 = time.time()
# (0) the two forms of R5 are the same set of (dirs, order)
from itertools import product, permutations
cnt = 0
for dirs in product((1, -1), repeat=5):
    for order in permutations(range(5)):
        tau = [0]*5
        for pos, x in enumerate(order): tau[x] = pos
        a = (dirs, order) in TYPESET; b = compact_ok(dirs, tau)
        assert a == b; cnt += a
print("R5 table and compact form agree on all 32*120 combinations; accepted:", cnt)

seen = {}; five = 0; viol = 0; pent = 0; mcheck = 0; mviol = 0; skipped = 0
# pentagons
for it in range(6000):
    Z = rand_polygon(5, rng); s = [rng.randint(-50, 50) for _ in range(5)]; d = [rng.randint(-50, 50) for _ in range(5)]
    data = change_data(Z, s, d)
    if data is None: skipped += 1; continue
    taus = [data[tuple(y for y in range(5) if y != x)][1] for x in range(5)]
    if len(set(taus)) < 5: skipped += 1; continue
    dirs = tuple(data[tuple(y for y in range(5) if y != x)][0] for x in range(5))
    order = tuple(sorted(range(5), key=lambda x: taus[x]))
    pent += 1; five += 1
    if (dirs, order) not in TYPESET: viol += 1
    seen[(dirs, order)] = seen.get((dirs, order), 0) + 1
print("pentagons: %d tested, %d skipped (not general), violations %d, types seen %d of 20" % (pent, skipped, viol, len(seen)))
# larger polygons: all five-sets, and rule (M) against direct plane test
for it in range(60):
    n = rng.randint(6, 12); Z = rand_polygon(n, rng)
    s = [rng.randint(-200, 200) for _ in range(n)]; d = [rng.randint(-200, 200) for _ in range(n)]
    data = change_data(Z, s, d)
    if data is None or len(set(v[1] for v in data.values())) < len(data): skipped += 1; continue
    for S in combinations(range(n), 5):
        taus = [data[tuple(y for y in S if y != S[x])][1] for x in range(5)]
        dirs = tuple(data[tuple(y for y in S if y != S[x])][0] for x in range(5))
        order = tuple(sorted(range(5), key=lambda x: taus[x]))
        five += 1
        if (dirs, order) not in TYPESET: viol += 1
        seen[(dirs, order)] = seen.get((dirs, order), 0) + 1
    alltau = set(v[1] for v in data.values())
    for rep in range(4):
        t = Fr(rng.randint(-3000, 3000), 997)
        if t in alltau: continue
        h = [s[i] + t*d[i] for i in range(n)]
        nf = 0
        for T in combinations(range(n), 3):
            direct = is_lower_face(Z, h, T)
            byrule = all(state(data, Q, t) == r for Q, r in member_reqs(T, n))
            mcheck += 1; mviol += (direct != byrule); nf += direct
        assert nf == n-2, (nf, n)
print("all five-sets tested: %d, R5 violations: %d, types seen: %d of 20 (min count %d)" % (five, viol, len(seen), min(seen.values())))
print("rule (M) vs direct plane test: %d triangle-time pairs, disagreements %d (each time gave exactly n-2 lower faces)" % (mcheck, mviol))
print("time %.1fs" % (time.time()-t0))
