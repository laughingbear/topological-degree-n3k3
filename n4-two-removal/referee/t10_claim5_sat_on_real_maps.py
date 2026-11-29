"""Claim 5 through the referee's SAT encoder: with chi fixed to the authors' integer counterexamples, the corresponding
'strengthening is violated' formula must be SAT (checks the referee's sum/greedy/window modes on real instances)."""
import sys, json
sys.path.insert(0, '/home/claude/referee')
from itertools import combinations
from ref_core import det4, deg
from ref_sat import build, solve
D = sys.argv[1]
for name, mode, bshift in (('map_average_V11_d8', 'sum', None), ('map_greedy_V10_d5', 'greedy', 0), ('map_window2_V10_d4', 'win2', 0),
                           ('map_window3_V10_d5', 'win3', 0), ('map_window4_V12_d8', 'win4', 0), ('map_pairbound_V9_d3', 'win1', 0),
                           ('map_window3_V10_d5', 'win3', 0)):
    C = [tuple(int(x) for x in v) for v in json.load(open('%s/%s.json' % (D, name)))]
    V = len(C); d = deg(C); b = (V - 3) // 2
    B = V * (V - 3) // 2 if mode == 'sum' else b
    for dd, exp in ((d, True), (d + 1, False)):
        E = build(V, mode, dd, B)
        ass = [E.var[S] if det4(*(C[i] for i in S)) > 0 else -E.var[S] for S in combinations(range(V), 4)]
        r, t, _ = solve(E, 'g4', ass)
        print("%s mode=%s d=%d chi fixed to the real map: %s (expected %s)" % (name, mode, dd, 'SAT' if r else 'UNSAT', 'SAT' if exp else 'UNSAT'), flush=True)
        assert r == exp
