# single_check.py -- P144: Lemma 1 (a single fan is worth <= b with NO relations, any twist): exact max of one fan's slot sum with no clauses but the
# slot definitions, V = 9..21, twists N = {} and N = {u-3, u+5} (arbitrary). Also checks that slot(u,j) = slot(u,j+1) != 0 is UNSAT for every j.
import tp, itertools, json
from pysat.solvers import Solver
from pysat.card import ITotalizer
out = []
for V in (9, 11, 13, 15, 17, 19, 21):
    for N in ((), (3, V - 2)):
        E = tp.Enc(V, tuple(N) + (0,)); L = []
        for (u, j) in [t for t in E.terms() if t[0] == 0]: p, m = E.slot(u, j); L += [-p, m]
        n = len(L) // 2; tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
        K = n
        while not S.solve(assumptions=[-tot.rhs[n - K]]): K -= 1
        cons = all(not S.solve(assumptions=[E.slot(0, j)[k], E.slot(0, (j + 1) % V)[k]]) for j in range(2, V - 3) for k in (0, 1))
        out.append({'V': V, 'twist': N, 'nslots': n, 'max': K, 'b': (V - 3) // 2, 'no_equal_consecutive': cons}); S.delete()
for o in out: print(json.dumps(o))
