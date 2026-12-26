# continuation of orders.py: the orders not reached in the first pass
import sys, time, json
from itertools import permutations
import z3
from solve import build, SIX11
PART = int(sys.argv[2]); BUDGET = float(sys.argv[1]); t0 = time.time()
done = {}
for p in (0, 1):
    for k, v in json.load(open("orders_%d.json" % p)).items():
        if v[1] is not None: done[k] = v[1]
half = [p for p in permutations(range(6)) if p < p[::-1]]
rest = [p for p in half if "".join(map(str, p)) not in done][PART::2]
s5, (tau5, dr5, t5, _) = build(11, SIX11, use_r5=True, r5_form="compact", order=[0])
res = {}
for perm in rest:
    if time.time()-t0 > BUDGET: break
    s5.push(); s5.add(z3.And([t5[perm[i]] < t5[perm[i+1]] for i in range(5)])); s5.set("timeout", 30000); r = str(s5.check()); s5.pop()
    res["".join(map(str, perm))] = r
    print("".join(str(x+1) for x in perm), r, "[%.0fs]" % (time.time()-t0), flush=True)
    json.dump(res, open("orders2_%d.json" % PART, "w"))
print("continuation part %d: %d of %d done" % (PART, len(res), len(rest)))
