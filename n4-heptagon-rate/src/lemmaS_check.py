# P496: numerical check of the symmetry used to halve the heptagon space (Lemma S in the record), on 9-point GP sign maps:
#   chi'(S) = chi(S) if {7,8} in S;  chi'(S) = -chi(S with 7 <-> 8) otherwise.
# Claim: chi' satisfies all GP relations, gain(chi') = gain(chi), heptagon' = -heptagon, J-state' = -(K-state), K-state' = -(J-state).
import random, sys
from pysat.solvers import Solver
from col9 import *
GP, nrel = gp_clauses(); s = Solver(name='cadical153', bootstrap_with=GP); random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
def tr(sg):
    out = {}
    for S in SETS:
        if 7 in S and 8 in S: out[VAR[S]] = sg[VAR[S]]
        else:
            S2 = tuple(sorted((8 if p == 7 else 7 if p == 8 else p) for p in S)); out[VAR[S]] = -sg[VAR[S2]]
    return out
n = 0; hist = {}
for it in range(3000):
    assum = [random.choice([1, -1]) * v for v in random.sample(range(1, NX + 1), 14)]
    if not s.solve(assumptions=assum): continue
    m = s.get_model(); sg = {v: (1 if m[v - 1] > 0 else -1) for v in range(1, NX + 1)}; t = tr(sg)
    assert all(any((t[abs(l)] > 0) == (l > 0) for l in c) for c in GP), "GP violated"
    g = gain_of(sg); assert gain_of(t) == g; hist[g] = hist.get(g, 0) + 1
    assert all(t[v] == -sg[v] for v in HV) and all(t[a] == -sg[b] for a, b in zip(JV, KV)) and all(t[b] == -sg[a] for a, b in zip(JV, KV))
    n += 1
print("Lemma S check: maps tested", n, "all pass; gain histogram", sorted(hist.items()))
