# Check 3: small unsatisfiable core for SIX11 (or SIX13) by deletion.  Own program (B390).
import sys, time, json, random
from itertools import combinations
import z3
from lib import *
from solve import build, SIX11, SIX13
name = sys.argv[1] if len(sys.argv) > 1 else "SIX11"
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
n, mem = (11, SIX11) if name == "SIX11" else (13, SIX13)
t0 = time.time()
s, (tau, dr, t, labels) = build(n, mem, use_r5=True, track=True, r5_form="table")
assert s.check() == z3.unsat
core = [str(c) for c in s.unsat_core()]
print("first core: %d R5 five-sets, %d member conditions, ORDER in core: %s [%.1fs]" % (sum(c.startswith("R5") for c in core), sum(c.startswith("M") for c in core), "ORDER" in core, time.time()-t0), flush=True)
def unsat(names):
    so = z3.Solver(); so.set("timeout", 60000)
    for nm in names: so.add(labels[nm])
    return so.check() == z3.unsat
# shrink by repeated core extraction
cur = core
for rnd in range(6):
    so = z3.Solver()
    for nm in cur: so.assert_and_track(labels[nm], z3.Bool(nm))
    assert so.check() == z3.unsat
    new = [str(c) for c in so.unsat_core()]
    if len(new) >= len(cur): break
    cur = new
print("after re-extraction: %d constraints [%.1fs]" % (len(cur), time.time()-t0), flush=True)
rng = random.Random(seed)
order = [c for c in cur if c.startswith("R5")]; rng.shuffle(order)
order += [c for c in cur if c.startswith("M")]
keep = list(cur)
for nm in order:
    trial = [c for c in keep if c != nm]
    if unsat(trial): keep = trial
r5 = sorted(c for c in keep if c.startswith("R5")); ms = sorted(c for c in keep if c.startswith("M"))
print("MINIMAL core (no single constraint can be dropped): %d five-sets, %d member conditions, ORDER %s [%.1fs]" % (len(r5), len(ms), "ORDER" in keep, time.time()-t0))
print("five-sets:", [c[3:].replace("_", ",") for c in r5])
print("member conditions (Mk_vV = member k (0-based) against corner V):", ms)
json.dump({"name": name, "n": n, "members": mem, "core": keep}, open("core_%s_%d.json" % (name, seed), "w"))
