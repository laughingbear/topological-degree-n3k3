# float LP cross-check of the exact 2D test on all triples of the m=6 configuration
import numpy as np, negctrl as nc, facecheck as fc
from scipy.optimize import linprog
from itertools import combinations
labs=[(t,i) for t,i,_ in nc.pts]; V={(t,i):np.array(v,float) for t,i,v in nc.pts}
for k in V: V[k]/=np.linalg.norm(V[k])
agree=dis=0
for tr in combinations(labs,3):
    ex=nc.isface(set(tr))
    if ex is None: continue
    others=[V[l] for l in labs if l not in tr]
    # maximise s: y.v_t=0, y.o>=s, |y|_inf<=1
    n=5; c=np.zeros(n+1); c[-1]=-1
    Aeq=np.array([list(V[l])+[0] for l in tr]); beq=np.zeros(3)
    Aub=np.array([list(-o)+[1] for o in others]); bub=np.zeros(len(others))
    r=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(-1,1)]*n+[(None,1)])
    lp = r.status==0 and -r.fun>1e-9
    agree+= (lp==ex); dis+= (lp!=ex)
print('agree',agree,'disagree',dis)
