# Fallback for check 2(ii)(b) on the exact files: an explicit MODEL of my system.  Perturb d by tiny exact rationals so that
# the data is in general position, re-check the members with planes, then check that the true (dir, tau) of ALL quadruples
# and the true times satisfy every R5 constraint (all five-sets) and every M constraint.  Then my system is SAT (model shown).
import sys, json, random, time
from itertools import combinations
from fractions import Fraction as Fr
from lib import *
D = "/home/claude/blitz-D-2026-12-26/step5/cp-twotop-build/"; rng = random.Random(7)
for fn in sys.argv[1:]:
    t0 = time.time()
    J = json.load(open(D+fn)); fr = lambda v: Fr(int(v[0]), int(v[1]))
    Z = [(fr(a), fr(b)) for a, b in J["z"]]; s = [fr(v) for v in J["s"]]; d0 = [fr(v) for v in J["d"]]
    mem = [tuple(sorted(m)) for m in J["members"]]; times = [fr(v) for v in J["times"]]; n = len(Z)
    if all(O(Z[i], Z[j], Z[k]) < 0 for i, j, k in combinations(range(n), 3)):
        print(fn, "corners are clockwise: numbering reversed (i -> n-1-i)")
        Z = Z[::-1]; s = s[::-1]; d0 = d0[::-1]; mem = [tuple(sorted(n-1-x for x in T)) for T in mem]
    assert all(O(Z[i], Z[j], Z[k]) > 0 for i, j, k in combinations(range(n), 3))
    for eps in (Fr(0), Fr(1, 10**9), Fr(1, 10**12), Fr(1, 10**15)):
        d = [x + eps*rng.randint(-1000, 1000) for x in d0]
        data = {}; ok = True
        for Q in combinations(range(n), 4):
            fd = Fq(Z, Q, d)
            if fd == 0: ok = False; break
            data[Q] = (1 if fd > 0 else -1, -Fq(Z, Q, s)/fd)
        if not ok or len(set(v[1] for v in data.values())) < len(data) or any(t in set(v[1] for v in data.values()) for t in times): continue
        if not all(is_lower_face(Z, [s[i]+t*d[i] for i in range(n)], T) for T, t in zip(mem, times)): continue
        viol = 0; five = 0
        for S in combinations(range(n), 5):
            qs = [tuple(y for y in S if y != S[x]) for x in range(5)]
            dirs = tuple(data[q][0] for q in qs); order = tuple(sorted(range(5), key=lambda x: data[qs[x]][1]))
            five += 1; viol += ((dirs, order) not in TYPESET)
        mv = sum(state(data, Q, t) != r for T, t in zip(mem, times) for Q, r in member_reqs(T, n))
        print("%s: n=%d, %d members, perturbation eps=%s: general position, members still lower faces (planes); ALL %d five-sets: R5 violations %d; M violations %d  => explicit model, my system is SAT: %s [%.0fs]" % (fn, n, len(mem), eps, five, viol, mv, viol == 0 and mv == 0, time.time()-t0), flush=True)
        break
    else: print(fn, "no general perturbation found")
