# Check 2(ii): realisable member lists must be SAT; exact files must satisfy rules and be SAT.
import sys, json, random, time
from itertools import combinations
from fractions import Fraction as Fr
import z3
from lib import *
from solve import build
rng = random.Random(3901)
t0 = time.time(); nsat = 0; nbad = 0; lists = 0
while lists < 24:
    n = rng.randint(9, 12); Z = rand_polygon(n, rng)
    s = [rng.randint(-200, 200) for _ in range(n)]; d = [rng.randint(-200, 200) for _ in range(n)]
    data = change_data(Z, s, d)
    if data is None or len(set(v[1] for v in data.values())) < len(data): continue
    taus = sorted(v[1] for v in data.values())
    # 6 random times spread among the change times
    idx = sorted(rng.sample(range(len(taus)-1), 6)); times = [(taus[i]+taus[i+1])/2 for i in idx]
    mem = []
    for t in times:
        h = [s[i] + t*d[i] for i in range(n)]
        faces = [T for T in combinations(range(n), 3) if is_lower_face(Z, h, T)]
        assert len(faces) == n-2
        mem.append(rng.choice(faces))
    lists += 1
    sol, _ = build(n, mem, use_r5=True, r5_form="compact" if lists % 2 else "table")
    r = sol.check(); nsat += (r == z3.sat); nbad += (r != z3.sat)
    print("random list %d n=%d members %s: %s" % (lists, n, mem, r), flush=True)
print("random realisable lists: %d, SAT %d, not SAT %d  [%.1fs]" % (lists, nsat, nbad, time.time()-t0))
D = "/home/claude/blitz-D-2026-12-26/step5/cp-twotop-build/"
for fn in ("hc_3_4.json", "twotop_4_first16.json"):
    J = json.load(open(D+fn)); fr = lambda v: Fr(int(v[0]), int(v[1]))
    Z = [(fr(a), fr(b)) for a, b in J["z"]]; s = [fr(v) for v in J["s"]]; d = [fr(v) for v in J["d"]]
    mem = [tuple(m) for m in J["members"]]; times = [fr(v) for v in J["times"]]; n = len(Z)
    conv = set(O(Z[i], Z[j], Z[k]) > 0 for i, j, k in combinations(range(n), 3))
    print(fn, "n=%d members=%d convex-ccw=%s times increasing=%s" % (n, len(mem), conv, all(a < b for a, b in zip(times, times[1:]))), flush=True)
    if conv == {False}:
        print("  corners are clockwise: reversing the numbering (i -> n-1-i)")
        Z = Z[::-1]; s = s[::-1]; d = d[::-1]; mem = [tuple(sorted(n-1-x for x in T)) for T in mem]
    allfaces = all(is_lower_face(Z, [s[i]+t*d[i] for i in range(n)], tuple(sorted(T))) for T, t in zip(mem, times))
    print("  members are lower faces at their times (direct plane test):", allfaces)
    # true change data (may be degenerate: count)
    nz = 0; data = {}
    for Q in combinations(range(n), 4):
        fd = Fq(Z, Q, d); fs = Fq(Z, Q, s)
        if fd == 0: nz += 1; continue
        data[Q] = (1 if fd > 0 else -1, -fs/fd)
    print("  quadruples %d, with F(d)=0: %d, distinct change times %d of %d" % (n*(n-1)*(n-2)*(n-3)//24, nz, len(set(v[1] for v in data.values())), len(data)))
    five = viol = deg = 0
    for S in combinations(range(n), 5):
        qs = [tuple(y for y in S if y != S[x]) for x in range(5)]
        if any(q not in data for q in qs) or len(set(data[q][1] for q in qs)) < 5: deg += 1; continue
        dirs = tuple(data[q][0] for q in qs); order = tuple(sorted(range(5), key=lambda x: data[qs[x]][1]))
        five += 1; viol += ((dirs, order) not in TYPESET)
    print("  five-sets in general position: %d, R5 violations: %d, degenerate five-sets skipped: %d" % (five, viol, deg))
    mv = 0; mc = 0
    for T, t in zip(mem, times):
        for Q, r in member_reqs(tuple(sorted(T)), n):
            fv = Fq(Z, Q, [s[i]+t*d[i] for i in range(n)]); mc += 1; mv += not (fv*r > 0)
    print("  member conditions (M) on true F values: %d, violated %d" % (mc, mv))
    t1 = time.time()
    sol, _ = build(n, [tuple(sorted(T)) for T in mem], use_r5=True, r5_form="compact"); sol.set("timeout", 200000)
    print("  my system (R4+R5+M, listed time order) on the member list:", sol.check(), "[%.1fs]" % (time.time()-t1), flush=True)
