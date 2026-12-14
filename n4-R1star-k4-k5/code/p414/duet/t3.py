import sys, time; import os as _os; sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # P414: was sys.path.insert(0,'/tmp/work')
from om import *
from scipy.optimize import milp, LinearConstraint, Bounds
def build(C, use_om=True, use_edge=True):
    N=C.N; circ=list(itertools.combinations(range(N),4)); ix={Q:i for i,Q in enumerate(circ)}; n=len(circ)
    rows=[];lb=[];ub=[]
    if use_om:
        for F in itertools.combinations(range(N),5):
            subs,pats=allowed5_exact(C,F)
            for p in itertools.product([1,-1],repeat=5):
                if p in pats: continue
                r=np.zeros(n); rhs=1
                for Q,s in zip(subs,p):
                    if s==1: r[ix[Q]]-=1; rhs-=1
                    else: r[ix[Q]]+=1
                rows.append(r); lb.append(rhs); ub.append(np.inf)
    if use_edge:
        for T in itertools.combinations(range(N),6):
            cyc=C.face(T)
            if not cyc or len(cyc)<4: continue
            m=len(cyc)
            for c4 in itertools.combinations(range(m),4):
                # sum alt eta in [-2,2]; eta=pos*(2x-1)
                r=np.zeros(n); const=0
                for sg,pidx in zip((1,-1,1,-1),c4):
                    Q=cyc[pidx]; pp=C.pos(Q); r[ix[Q]]+=2*sg*pp; const-=sg*pp
                rows.append(r); lb.append(-2-const); ub.append(2-const)
    pairs=C.pairs(); c=np.zeros(n); const=0
    for (i,j) in pairs:
        Q=(i-1,i,j-1,j); w=C.iota(i,j)*C.pos(Q); c[ix[Q]]-=2*w; const+=w
    cons=[LinearConstraint(np.array(rows),lb,ub)] if rows else []
    res=milp(c,constraints=cons,integrality=np.ones(n),bounds=Bounds(0,1),options={'time_limit':600})
    return -(res.fun)+(-const)*0 - const*(-1) if False else (-res.fun - const), len(pairs), res.status
def phi_true(C, delta=1e-5):
    pairs=C.pairs(); N=C.N; m=len(pairs); A=[]
    if m==0: return 0
    for (i,j) in pairs:
        Q=(i-1,i,j-1,j); cq=[abs(float(x)) for x in C.dep(Q)]; sc=sum(cq); row=np.zeros(N)
        for x,l in zip(cq,Q): row[l]=x/sc
        A.append(row)
    A=np.array(A); M=2.0
    c=np.concatenate([np.zeros(N),-2*np.array([C.iota(i,j) for (i,j) in pairs],float)])
    cons=[LinearConstraint(np.hstack([A,-M*np.eye(m)]),np.full(m,delta-M),np.full(m,-delta))]
    res=milp(c,constraints=cons,integrality=np.concatenate([np.zeros(N),np.ones(m)]),bounds=Bounds(np.concatenate([-np.ones(N),np.zeros(m)]),np.ones(N+m)),options={'time_limit':300})
    return round(-res.fun-sum(C.iota(i,j) for (i,j) in pairs))
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 7)
    k=int(sys.argv[1]); N=2*k+2
    nr=int(sys.argv[3]) if len(sys.argv)>3 else 6
    def pert(scale):
        while True:
            Z=zigzag(N); G=[tuple(int(round(x*1000+rng.normal()*scale*1000*max(1,abs(x)))) for x in g) for g in Z.G]
            C=Conf(G)
            if C.generic(): return C
    def sph():
        while True:
            C=Conf([tuple(int(round(x)) for x in rng.normal(size=3)*1000) for _ in range(N)])
            if C.generic() and len(C.pairs())>=k*k-2: return C
    confs=[("zigzag",zigzag(N))]+[(f"pert0.3_{t}",pert(0.3)) for t in range(nr)]+[(f"sphere{t}",sph()) for t in range(nr)]
    for name,C in confs:
        t=time.time()
        om,U,s1=build(C,True,False); ed,_,s2=build(C,False,True); both,_,s3=build(C,True,True); tr=phi_true(C)
        print(f"k={k} {name}: U={U} k2={k*k} Phi_true={tr} Phi_OM={om:.0f} Phi_edge={ed:.0f} Phi_OM+edge={both:.0f} status={s1,s2,s3} {time.time()-t:.1f}s",flush=True)
