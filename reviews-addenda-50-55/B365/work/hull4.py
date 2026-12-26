# points p in Z^4, all heights 1; for every member t a rational y_t with y_t.p=1 on t, <1 at all other points. exact final check
import numpy as np, sys, json, itertools
from math import gcd
from scipy.optimize import minimize, linprog
M=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); n=4*M-1
T=np.array([[j-k+M-1,2*M-1+j,3*M-1+k] for j in range(M) for k in range(M)]); q=len(T)
on=np.zeros((q,n)); 
for i,t in enumerate(T): on[i,t]=1
def f(z):
    x=z[:4*n].reshape(n,4); y=z[4*n:].reshape(q,4)
    g=y@x.T-1; m=.03
    e=np.where(on>0,3*g,np.maximum(0,g+m))
    w=np.where(on>0,9*g,np.maximum(0,g+m))*2
    return (e**2).sum(), np.concatenate([(w.T@y).ravel(),(w@x).ravel()])
def exact(X):
    out=[]
    for t in T:
        A=[list(map(int,X[p])) for p in t]
        o=[p for p in range(n) if p not in t]
        # float LP for direction then exact solve with 4th equation y.w=c
        r=linprog([0]*4+[-1],A_ub=np.c_[X[o],np.ones(len(o))],b_ub=np.ones(len(o)),A_eq=np.c_[X[t],np.zeros(3)],b_eq=np.ones(3),bounds=[(None,None)]*4+[(None,1)])
        if r.status!=0 or r.x[4]<=1e-7: return None
        ok=None
        for i in range(4):
            for den in (10,100,1000,10000,100000):
                num=int(round(r.x[i]*den*100)); 
                import fractions; F=fractions.Fraction
                R=[[F(v) for v in a]+[F(1)] for a in A]+[[F(int(c==i)) for c in range(4)]+[F(num,den*100)]]
                try:
                    for c in range(4):
                        pv=next(r_ for r_ in range(c,4) if R[r_][c]!=0); R[c],R[pv]=R[pv],R[c]
                        R[c]=[v/R[c][c] for v in R[c]]
                        for r_ in range(4):
                            if r_!=c: R[r_]=[a-R[r_][c]*b for a,b in zip(R[r_],R[c])]
                except StopIteration: continue
                y=[R[c][4] for c in range(4)]
                if all(sum(y[c]*int(X[p][c]) for c in range(4))<1 for p in o): ok=y;break
            if ok: break
        if not ok: return None
        L=1
        for v in ok: L=L*v.denominator//gcd(L,v.denominator)
        out.append([int(v*L) for v in ok]+[L])
    return out
for tr in range(int(sys.argv[3])):
    x=rng.normal(size=(n,4)); x/=np.linalg.norm(x,axis=1)[:,None]
    y=x[T].sum(1); y/=np.linalg.norm(y,axis=1)[:,None]
    r=minimize(f,np.r_[x.ravel(),y.ravel()],jac=True,method='L-BFGS-B',options=dict(maxiter=5000))
    if r.fun<1e-3:
        for S in (5,10,20,50,100,1000,10000):
            X=np.rint(r.x[:4*n].reshape(n,4)*S).astype(int); y=exact(X)
            if y: print(json.dumps(dict(M=M,S=S,tr=tr,pts=X.tolist(),y=y))); sys.exit()
print('none')
