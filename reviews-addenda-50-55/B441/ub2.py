import sys,itertools,time,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import coo_matrix
from fam import mem
from rulecheck import bad
import pickle,os
def run(m,corner=False,tl=900,lemma=True):
    Z=mem(m,corner);n=len(Z);t0=time.time()
    f=f'tri_{m}_1_0.pkl'
    if os.path.exists(f) and not corner:
        d=pickle.load(open(f,'rb')); assert d[3]==Z; B=d[4]; src='exact'
    else: B=[t for t in itertools.combinations(range(n),3) if bad([Z[i] for i in t])]; src='rule'
    r=[];c=[];v=[];ub=[];k=0
    def add(terms,u):
        nonlocal k
        for a,b in terms: r.append(k);c.append(a);v.append(b)
        ub.append(u);k+=1
    if lemma: # x=lo+hi+mid
        nv=3*n; X=lambda i:[(i,1),(n+i,1),(2*n+i,1)]
        for i in range(n): add(X(i),1)
        for d in {a-b for a,b in Z}:
            I=[i for i in range(n) if Z[i][0]-Z[i][1]==d]
            add([(i,1) for i in I],1);add([(n+i,1) for i in I],1)
        for b in range(1,m+1): add([(2*n+i,1) for i in range(n) if Z[i][1]==b],1)
    else: nv=n; X=lambda i:[(i,1)]
    for t in B: add(sum((X(i) for i in t),[]),2)
    add([(i,-1) for i in range(nv)],-(3*m-5))
    A=coo_matrix((v,(r,c)),shape=(k,nv)).tocsr()
    s=milp(-np.ones(nv),constraints=LinearConstraint(A,-np.inf,np.array(ub)),integrality=np.ones(nv),bounds=Bounds(0,1),options=dict(time_limit=tl))
    print(m,'corner' if corner else '',src,'lemma' if lemma else 'plain','status',s.status,'best',-s.fun if s.fun is not None else None,'bound',-s.mip_dual_bound if s.mip_dual_bound is not None else None,'3m-6=',3*m-6,'%.0fs'%(time.time()-t0),flush=True)
if __name__=='__main__':
    for a in sys.argv[2:]: run(int(a),tl=int(sys.argv[1]),lemma=True)
