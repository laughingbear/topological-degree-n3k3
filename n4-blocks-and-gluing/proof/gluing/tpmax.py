
import tp, sys, json
from pysat.solvers import Solver
from pysat.card import ITotalizer
V = int(sys.argv[1]); U = tuple(int(x) for x in sys.argv[2].split(','))
E = tp.build(V, U, 'transfer'); T = E.terms(); L = []
for (u, j) in T: p, m = E.slot(u, j); L += [-p, m]
tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
K = len(U) * ((V - 3) // 2)
while not S.solve(assumptions=[-tot.rhs[len(T) - K]]): K -= 1
print(K)
