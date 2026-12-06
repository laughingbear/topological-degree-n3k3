# mx.py -- exact max of S_U in a family: T (transfer), G (GP only: all (R) dropped), GD (T minus (R) meeting D). Usage: python3 mx.py V U fam [D]
import sys, json, tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
V = int(sys.argv[1]); U = tuple(int(x) % V for x in sys.argv[2].split(',')); fam = sys.argv[3]
D = set(int(x) % V for x in sys.argv[4].split(',')) if len(sys.argv) > 4 and sys.argv[4] else set()
if fam == 'G': tp.DROP = set(range(V))
elif fam == 'GD': tp.DROP = D
E = tp.build(V, U, 'transfer'); T = E.terms(); L = []
for (u, j) in T: p, m = E.slot(u, j); L += [-p, m]
tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
K = len(U) * ((V - 3) // 2)
while not S.solve(assumptions=[-tot.rhs[len(T) - K]]): K -= 1
print(json.dumps({'V': V, 'U': U, 'fam': fam, 'D': sorted(D), 'max': K, 'b': (V-3)//2}), flush=True)
