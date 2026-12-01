# cross-check lattice demand against the old per-ordering demand (rad.py style) and Lemma W in the pattern-only setting
import itertools, sys
from pysat.solvers import Cadical153
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pat import Enc, types, best
ok = bad = 0
for V in range(7, 12):
    b = (V - 3) // 2
    for h in (1, 2, 3):
        for U in types(V, h):
            D, _ = best(V, U)
            res = []
            for K in (h * b - D, h * b - D + 1):
                E = Enc(V); E.demand_old(U, K); s = Cadical153(bootstrap_with=E.cl); res.append(s.solve()); s.delete()
            if res == [True, False]: ok += 1
            else: bad += 1; print('MISMATCH', V, h, U, D, res)
    print(V, 'ok', ok, 'bad', bad, flush=True)
