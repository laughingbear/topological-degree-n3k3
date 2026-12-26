import pickle,time
from core import *
from pysat.solvers import Solver
s=Track(4,3); pr,tot,var=pickle.load(open('rules_43_0_full.pkl','rb')); assert var==s.var
cl=[c for c in s.S_clauses()]+[list(c) for c in pr]+[list(c) for c in tot]
open('f.cnf','w').write('p cnf %d %d\n'%(len(var),len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
for nm in('glucose4','minisat22','cadical195'):
    t=time.time()
    S=Solver(name=nm,bootstrap_with=cl,with_proof=(nm=='glucose4')); r=S.solve(); print(nm,r,round(time.time()-t,1),flush=True)
    if nm=='glucose4':
        pf=S.get_proof(); print('proof lines',len(pf)); open('f.drup','w').write('\n'.join(pf)+'\n')
S=Solver(name='cadical195',bootstrap_with=cl[:-len(tot)]); print('without triple rules',S.solve())
S=Solver(name='cadical195',bootstrap_with=[c for c in s.S_clauses()]+[list(c) for c in tot]); print('without pair rules',S.solve())
