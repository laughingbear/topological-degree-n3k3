# Check 5: all 720 time orders of the six members (SIX11).  perm = (member index at first time, ..., at last time), 0-based.
import sys, time, json
from itertools import permutations
import z3
from lib import *
from solve import build, SIX11
BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 600
t0 = time.time()
s4, (tau4, dr4, t4, _) = build(11, SIX11, use_r5=False, order=[0])
s5, (tau5, dr5, t5, _) = build(11, SIX11, use_r5=True, r5_form="compact", order=[0])
res = {}
def chk(s, t, perm, to):
    s.push(); s.add(z3.And([t[perm[i]] < t[perm[i+1]] for i in range(5)])); s.set("timeout", to)
    r = str(s.check()); s.pop(); return r
r4sat = []
for perm in permutations(range(6)):
    r = chk(s4, t4, perm, 20000); res["".join(map(str, perm))] = [r, None]
    if r != "unsat": r4sat.append(perm)
print("R4 only: sat for %d of 720 orders, unsat %d [%.1fs]" % (len(r4sat), 720-len(r4sat), time.time()-t0), flush=True)
assert len(r4sat) == 720
done = 0
PART = int(sys.argv[2]); half = [p for p in r4sat if p < p[::-1]]  # time reversal symmetry: order sat <=> reversed order sat
for perm in half[PART::2]:
    if time.time()-t0 > BUDGET: break
    r = chk(s5, t5, perm, 30000); res["".join(map(str, perm))][1] = r; done += 1
    print("".join(str(x+1) for x in perm), r, "[%.0fs]" % (time.time()-t0), flush=True)
    json.dump(res, open("orders_%d.json" % PART, "w"))
full = [k for k, v in res.items() if v[1] is not None]
print("R4+R5 decided for %d of the %d R4-sat orders: sat %d, unsat %d, unknown %d; not reached: %d [%.0fs]" % (done, len(r4sat),
      sum(res[k][1] == "sat" for k in full), sum(res[k][1] == "unsat" for k in full), sum(res[k][1] == "unknown" for k in full), len(r4sat)-done, time.time()-t0))
print("SAT orders under R4+R5 (members numbered 1..6 as listed, written in order of time):", ["".join(str(int(c)+1) for c in k) for k in full if res[k][1] == "sat"])
json.dump(res, open("orders_%d.json" % PART, "w"))
