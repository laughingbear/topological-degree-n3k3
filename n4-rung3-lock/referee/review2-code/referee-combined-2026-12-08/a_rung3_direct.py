# Referee A2: is "rung 3 verified at V <= 16" reproducible?  One vertex (v = 0), ALL 3-term GP on V points, rows 1..6 of the whole
# staircase (cells (i,c), 1 <= i <= 6, i+2 <= c <= V-2): maximum of the signed sinks; rung 3 says <= 4b - 6 at even V (b = floor((V-3)/2)).
#   python3 a_rung3_direct.py V
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_allgp
from pysat.card import ITotalizer
from pysat.solvers import Cadical153
V = int(sys.argv[1]); b = (V - 3) // 2; law = 4 * b - 6; t0 = time.time()
e = Enc(); sys_allgp(e, V); cells = [(i, c) for i in range(1, 7) for c in range(i + 2, V - 1)]; lits = []
for (i, c) in cells:
    p, n = e.cell(i, c); lits += [p, -n]
N = len(lits); tot = ITotalizer(lits=[-l for l in lits], ubound=N, top_id=e.nv)
with Cadical153(bootstrap_with=e.cl + tot.cnf.clauses) as so:
    for g in (law, law + 1):
        r = so.solve(assumptions=[-tot.rhs[N - (g + len(cells))]])
        print(f"V={V} b={b}: rows 1-6 ({len(cells)} cells), all GP ({e.nrel} relations): total >= {g} ({'4b-6' if g == law else '4b-5'}): "
              f"{'SAT' if r else 'UNSAT'}  [{time.time()-t0:.0f}s]", flush=True)
