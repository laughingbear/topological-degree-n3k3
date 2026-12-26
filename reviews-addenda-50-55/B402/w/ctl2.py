import sys,time;sys.path.insert(0,'w');import pp;from pp import *
ps=parse('patterns.pat');mode=sys.argv[1]
class Rec(object):
    def __init__(s,n): s.s=Solver(n);s.c=[]
    def add_clause(s,c): s.c.append(list(c));s.s.add_clause(c)
    def __getattr__(s,k): return getattr(s.s,k)
t0=time.time()
if mode=='second':
    pp.Solver=Rec;bad=0
    for p in ps:
        m=M(p);r=m.solve(tl=300);s2=Solver('minisat22',bootstrap_with=m.A.c)
        if r[0]!='UNSAT' or s2.solve(): bad+=1;print('BAD',p['id'],flush=True)
    print('final clause sets',len(ps),'not UNSAT for MiniSat',bad,round(time.time()-t0))
else:
    a=[];b=[]
    for p in ps:
        if p['n']>6 and p['id'] not in(107,): continue
        a.append((p['id'],M(p,useV=False).solve(tl=6)[0]));b.append((p['id'],M(p,rho=p['rho']+1).solve(tl=6)[0]))
        if len(a)%8==0 or 1: print('noV',a[-1],'rho+1',b[-1],p['rho'],round(time.time()-t0),flush=True)
