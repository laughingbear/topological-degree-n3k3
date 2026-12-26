# Small core by lazy constraint generation: solve with few five-sets, add five-sets that the model violates, repeat until unsat;
# then deletion.  Own program (B390).  Output: core_<name>_lazy.json in the same format as core.py.
import sys, time, json, random
from itertools import combinations
from fractions import Fraction as Fr
import z3
from lib import *
from solve import build, SIX11, SIX13
name = sys.argv[1]; n, mem = (11, SIX11) if name == "SIX11" else (13, SIX13)
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); t0 = time.time()
allfive = list(combinations(range(n), 5))
def r5con(S, tau, dr):
    qs = [tuple(y for y in S if y != S[x]) for x in range(5)]
    alts = []
    for dirs, ordr in TYPES:
        alts.append(z3.And([dr[qs[x]] if dirs[x] > 0 else z3.Not(dr[qs[x]]) for x in range(5)] + [tau[qs[ordr[i]]] < tau[qs[ordr[i+1]]] for i in range(4)]))
    return z3.Or(alts)
s, (tau, dr, t, _) = build(n, mem, use_r5=False)
allq = list(combinations(range(n), 4))
s.add(z3.Distinct([tau[Q] for Q in allq]))
chosen = []
while True:
    r = s.check()
    if r == z3.unsat: break
    m = s.model()
    val = {Q: m.eval(tau[Q], model_completion=True).as_fraction() for Q in allq}
    dv = {Q: 1 if z3.is_true(m.eval(dr[Q], model_completion=True)) else -1 for Q in allq}
    bad = []
    for S in allfive:
        qs = [tuple(y for y in S if y != S[x]) for x in range(5)]
        if (tuple(dv[q] for q in qs), tuple(sorted(range(5), key=lambda x: val[qs[x]]))) not in TYPESET: bad.append(S)
    assert bad, "model satisfies everything?!"
    rng.shuffle(bad)
    act = set(Q for T in mem for Q, _ in member_reqs(T, n)) | set(tuple(y for y in S if y != x) for S in chosen for x in S)
    bad.sort(key=lambda S: -sum(tuple(y for y in S if y != x) in act for x in S)); add = bad[:8]
    for S in add: s.add(r5con(S, tau, dr)); chosen.append(S)
    print("five-sets so far %d (model violated %d) [%.0fs]" % (len(chosen), len(bad), time.time()-t0), flush=True)
print("unsat with %d five-sets [%.0fs]" % (len(chosen), time.time()-t0), flush=True)
# deletion on five-sets, then member conditions
def solver(fives, mnames):
    so, (tau2, dr2, t2, lab) = build(n, mem, use_r5=True, track=True, r5_form="table", fivesets=fives)
    return lab
lab = solver(chosen, None)
names = list(lab.keys())
def unsat(ns):
    so = z3.Solver(); so.set("timeout", 60000); so.add([lab[x] for x in ns]); return so.check() == z3.unsat
so = z3.Solver()
for x in names: so.assert_and_track(lab[x], z3.Bool(x))
assert so.check() == z3.unsat
keep = [str(c) for c in so.unsat_core()]
for x in sorted(keep, key=lambda c: (not c.startswith("R5"), rng.random())):
    if x == "ORDER": continue
    tr = [c for c in keep if c != x]
    if unsat(tr): keep = tr
r5 = sorted(c for c in keep if c.startswith("R5")); ms = sorted(c for c in keep if c.startswith("M"))
print("MINIMAL core: %d five-sets, %d member conditions [%.0fs]" % (len(r5), len(ms), time.time()-t0))
print("five-sets:", [c[3:].replace("_", ",") for c in r5]); print("member conditions:", ms)
json.dump({"name": name, "n": n, "members": mem, "core": keep}, open("core_%s_lazy.json" % name, "w"))
