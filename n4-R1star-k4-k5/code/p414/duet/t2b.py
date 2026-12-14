import sys; import os as _os; sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # P414: was sys.path.insert(0,'/tmp/work')
from om import *
from scipy.optimize import linprog
def oms(C,T):
    T=tuple(sorted(T)); circ=list(itertools.combinations(T,4)); ix={Q:i for i,Q in enumerate(circ)}
    cons=[]
    for F in itertools.combinations(T,5):
        subs,pats=allowed5_exact(C,F); cons.append(([ix[Q] for Q in subs],pats))
    sols=[]
    def rec(p):
        if len(p)==len(circ): sols.append(tuple(p)); return
        for s in (1,-1):
            p.append(s)
            if all(tuple(p[i] for i in idx) in pats for idx,pats in cons if max(idx)<len(p)): rec(p)
            p.pop()
    rec([]); return circ,sols
def realisable(C,circ,sv,T):
    T=tuple(sorted(T)); A=[]
    for Q,s in zip(circ,sv):
        row=np.zeros(len(T))
        for x,l in zip(C.dep(Q),Q): row[T.index(l)]=-s*float(x)
        A.append(row)
    r=linprog(np.zeros(len(T)),A_ub=np.array(A),b_ub=-np.ones(len(A)),bounds=[(None,None)]*len(T),method='highs')
    return r.status==0
rng=np.random.default_rng(5)
for trial in range(10):
    C=randconf(6,rng); circ,sols=oms(C,range(6))
    nr=sum(realisable(C,circ,s,range(6)) for s in sols)
    print(f"6 random vectors: OM liftings {len(sols)}, realisable {nr}")
for N in (7,):
  for trial in range(3):
    C=randconf(N,rng); circ,sols=oms(C,range(N))
    nr=sum(realisable(C,circ,s,range(N)) for s in sols)
    print(f"{N} random vectors: OM liftings {len(sols)}, realisable {nr}")
