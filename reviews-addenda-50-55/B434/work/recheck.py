# final clause set and every learned fact again, other solver (Glucose 4), fresh; learned facts from a geometry built separately from the main run
import sys,time
from pysat.solvers import Solver
import sat
real=sat.Solver
class T:
    def __init__(s,name): s.s=real(name=name);s.c=[]
    def add_clause(s,c): s.c.append(list(c));s.s.add_clause(c)
    def __getattr__(s,a): return getattr(s.s,a)
sat.Solver=T
for w in sys.argv[1].split(','):
    m=sat.M(w);r=m.run(300)[0]
    G=real(name='glucose4',bootstrap_with=m.rs.c)
    bad=sum(G.solve(assumptions=[sig*m.g(F+(m.R,))]+core) for F,sig,core in m.learn)
    H=real(name='glucose4',bootstrap_with=m.main.c)
    print(w,r,'learned',len(m.learn),'not confirmed',bad,'final clauses satisfiable by Glucose4:',H.solve(),flush=True)
