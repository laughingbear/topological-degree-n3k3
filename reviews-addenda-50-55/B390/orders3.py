# re-run of the orders that timed out (30 s limit under load) with a 150 s limit, fresh solver each
import sys, json, os, time, z3
from solve import build, SIX11
res = {}
for f in ("orders_0.json", "orders_1.json"):
    for k, v in json.load(open(f)).items():
        if v[1] not in (None, "sat", "unsat"): res[k] = v[1]
for f in ("orders2_0.json", "orders2_1.json"):
    if os.path.exists(f):
        for k, v in json.load(open(f)).items():
            if v not in ("sat", "unsat"): res[k] = v
out = {}; t0 = time.time()
for k in sorted(res)[int(sys.argv[1])::2]:
    perm = [int(c) for c in k]
    s, _ = build(11, SIX11, use_r5=True, r5_form="table", order=perm); s.set("timeout", 150000)
    out[k] = str(s.check()); print("".join(str(x+1) for x in perm), out[k], "[%.0fs]" % (time.time()-t0), flush=True)
    json.dump(out, open("orders3_%s.json" % sys.argv[1], "w"))
