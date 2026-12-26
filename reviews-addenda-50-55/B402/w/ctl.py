import sys;sys.path.insert(0,'w');import pp;from pp import *
ps=parse('patterns.pat')
class Rec(object):
    def __init__(s,n): s.s=Solver(n);s.c=[];
    def add_clause(s,c): s.c.append(list(c));s.s.add_clause(c)
    def __getattr__(s,k): return getattr(s.s,k)
pp.Solver=Rec
bad=0;tight=0;tot=0;nov=[];ce=0
import time;t0=time.time()
for p in ps:
    m=M(p);r=m.solve();tot+=1
    s2=Solver('minisat22',bootstrap_with=m.A.c)
    if r[0]!='UNSAT' or s2.solve(): bad+=1;print('BAD',p['id'])
    if p['n']<=7:
        m=M(p,useV=False);r=m.solve(tl=20)
        if r[0]=='SAT': nov.append(p['id'])
        m=M(p,rho=p['rho']+1);r=m.solve(tl=20)
        tight+=r[0]=='SAT'
print('patterns',tot,'second solver disagreements',bad,'SAT without (V)',nov,'SAT at rho+1 (n<=7)',tight,round(time.time()-t0))
