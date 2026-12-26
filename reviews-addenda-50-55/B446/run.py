import sys,time
from collections import Counter
from rules import *
def go(p,m,use=ALL,solver='cadical153',forms=(0,1,2,3)):
    t=time.time(); e=Enc(*grid(p,m),use=use,forms=forms); 
    with Solver(name=solver,bootstrap_with=e.cl) as S: r=S.solve()
    print(p,m,'without',[x for x in ALL if x not in use],'forms',forms,solver,'vars',e.n,'clauses',len(e.cl),'SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True); return r
if __name__=='__main__':
    no=lambda *x:tuple(a for a in ALL if a not in x)
    e=Enc(*grid(4,5)); print(Counter(e.tag))
    go(3,3);go(3,4);go(4,3);go(4,4)
    go(4,5,no('J','K'))
    go(4,5)
    go(4,5,no('J'));go(4,5,no('K'))
    go(5,4)
    go(4,5,solver='glucose4')
    go(5,5,no('J','K'));go(5,5)
    for x in ('S1','S2','S3','S4','S5'): go(4,5,no(x))
