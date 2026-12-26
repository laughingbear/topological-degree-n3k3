# Check 2(ii)(b) through the z3 encoding itself: plug the true (exact, slightly perturbed if needed) directions, change times
# and member times of the file into MY z3 system (solve.build, all five-sets) and ask z3: must be sat.
import sys, json, random, time
from itertools import combinations
from fractions import Fraction as Fr
import z3
from lib import *
from solve import build
D = "/home/claude/blitz-D-2026-12-26/step5/cp-twotop-build/"; rng = random.Random(7)
fn = sys.argv[1]; t0 = time.time()
J = json.load(open(D+fn)); fr = lambda v: Fr(int(v[0]), int(v[1]))
Z = [(fr(a), fr(b)) for a, b in J["z"]]; s = [fr(v) for v in J["s"]]; d0 = [fr(v) for v in J["d"]]
mem = [tuple(sorted(m)) for m in J["members"]]; times = [fr(v) for v in J["times"]]; n = len(Z)
if all(O(Z[i], Z[j], Z[k]) < 0 for i, j, k in combinations(range(n), 3)):
    Z = Z[::-1]; s = s[::-1]; d0 = d0[::-1]; mem = [tuple(sorted(n-1-x for x in T)) for T in mem]
for eps in (Fr(0), Fr(1, 10**9), Fr(1, 10**12)):
    d = [x + eps*rng.randint(-1000, 1000) for x in d0]
    data = {}
    for Q in combinations(range(n), 4):
        fd = Fq(Z, Q, d)
        if fd == 0: data = None; break
        data[Q] = (1 if fd > 0 else -1, -Fq(Z, Q, s)/fd)
    if data and len(set(v[1] for v in data.values())) == len(data): break
sol, (tau, dr, t, _) = build(n, mem, use_r5=True, r5_form="compact")
for Q, (dv, tv) in data.items():
    sol.add(tau[Q] == z3.RealVal(str(tv))); sol.add(dr[Q] if dv > 0 else z3.Not(dr[Q]))
for k, tv in enumerate(times): sol.add(t[k] == z3.RealVal(str(tv)))
print("%s: n=%d, %d members, eps=%s: z3 on my full system with the true values plugged in: %s [%.0fs]" % (fn, n, len(mem), eps, sol.check(), time.time()-t0), flush=True)
