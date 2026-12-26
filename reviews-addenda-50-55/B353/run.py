import sys,time,numpy as np
from core import *
from pysat.solvers import Solver
K,R=int(sys.argv[1]),int(sys.argv[2]); drop=eval(sys.argv[3]) if len(sys.argv)>3 else (); plus=sys.argv[4] if len(sys.argv)>4 else 'full'
s=selftest(K,R) if plus=='full' else None
s=Track(K,R,drop,plus); s.setup(); t0=time.time()
sol=Solver(name='cadical153'); n=0
for c in s.S_clauses(): sol.add_clause(c); n+=1
print('unknown',len(s.var),'S clauses',n,'members',len(s.mem),time.time()-t0,flush=True)
print('S alone sat?',sol.solve(),time.time()-t0,flush=True)
pr=s.pair_all()
for c in pr: sol.add_clause(list(c))
print('pair clauses',len(pr),flush=True); tot=set();it=0
rules=[list(c) for c in pr]
while True:
    r=sol.solve(); it+=1
    if not r: print('UNSAT round',it,'triple clauses',len(tot),time.time()-t0,flush=True);break
    m=sol.get_model(); val=np.zeros(len(s.var)+1,int)
    for x in m:
        if abs(x)<=len(s.var): val[abs(x)]=1 if x>0 else -1
    val[val==0]=1
    new,cnt=s.broken(val); new-=tot
    print('round',it,'broken uses',cnt,'new',len(new),time.time()-t0,flush=True)
    if cnt==0: print('SAT: model breaks no pair/triple rule',flush=True);break
    for c in new: sol.add_clause(list(c))
    tot|=new
import pickle; pickle.dump((pr,tot,s.var),open('rules_%d%d_%s_%s.pkl'%(K,R,len(drop),plus),'wb'))
