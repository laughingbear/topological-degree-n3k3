"""Validation of the referee's encoder on REAL maps: with all chirotope variables fixed to the signs of a real
integer map (assumptions), (i) all GP clauses hold, (ii) 'deg=d at every vertex' is SAT exactly for d = true degree,
(iii) 'M4(v) on C minus S <= m' for all v is SAT exactly when m >= true deg(C minus S)."""
import sys, json, glob, random
sys.path.insert(0, '/home/claude/referee')
from ref_core import *
from ref_sat import Enc, without
from pysat.solvers import Solver
from itertools import combinations

rng = random.Random(7)
maps = [[tuple(int(x) for x in v) for v in json.load(open(f))] for f in sorted(glob.glob(sys.argv[1] + '/map_*.json'))]
maps += [rand_map(V, 30, rng) for V in (7, 7, 8, 8, 9, 9, 10, 10, 11) for _ in range(3)]
nchecks = 0
for C in maps:
    V = len(C)
    full = tuple(range(V))
    E0 = Enc(V)
    ass = [E0.var[S] if det4(*(C[i] for i in S)) > 0 else -E0.var[S] for S in combinations(range(V), 4)]
    with Solver(name='g4', bootstrap_with=E0.cl) as s:
        assert s.solve(assumptions=ass), "GP clauses violated by a real map!"
    d = deg(C)
    sets = [(j,) for j in range(V)] + [(j, (j + 1) % V) for j in range(V)] + rng.sample(list(combinations(range(V), 2)), 6)
    E = Enc(V)
    queries = []          # (assumption literals or False, expected answer)
    def lits(kind, vs, m):
        out = []
        for v in vs:
            l = (E.le_lit if kind == 'le' else E.ge_lit)(vs, v, m)
            if l is False:
                return False
            if l is not None:
                out.append(l)
        return out
    for dd in (d - 1, d, d + 1):
        a, bq = lits('le', full, dd), lits('ge', full, dd)
        queries.append((False if (a is False or bq is False) else a + bq, dd == d))
    for S in sets:
        vs = without(V, S)
        dS = deg(C, V, S)
        for m in (dS - 1, dS, dS + 1):
            queries.append((lits('le', vs, m), m >= dS))
            queries.append((lits('ge', vs, m), m <= dS))
    with Solver(name='g4', bootstrap_with=E.cl) as s:
        for q, exp in queries:
            got = False if q is False else s.solve(assumptions=ass + q)
            assert got == exp, (V, d, q, exp)
            nchecks += 1
    print("V=%d deg=%d ok" % (V, d), flush=True)
print("encoder validated on %d real maps, %d cardinality checks, all consistent with exact degrees" % (len(maps), nchecks))
