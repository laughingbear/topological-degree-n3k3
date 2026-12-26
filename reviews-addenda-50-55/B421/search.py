import numpy as np, sys, time
from fractions import Fraction as F
from scipy.optimize import minimize
from part2 import face
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
def margin(p,tri):
    X=np.array(p); X=X/np.linalg.norm(X,axis=1)[:,None]; w=9
    for T in tri:
        u,s,vt=np.linalg.svd(X[list(T)])
        O=np.delete(X,T,0)@vt[3:].T
        th=np.sort(np.arctan2(O[:,1],O[:,0])); g=max(np.max(np.diff(th)),th[0]+2*np.pi-th[-1])
        w=min(w,(g-np.pi), 9 if s[2]>1e-9 else -1)
    return w
def five(x,sg,m,ex=False):
    c=lambda v:F(float(v)).limit_denominator(10**6) if ex else v
    lam=[c(v) for v in np.exp(np.append(x[:4],0.))]; h=[c(v) for v in x[4:9]]
    one=F(1) if ex else 1.
    p=[[one*(r==j) for r in range(5)] for j in range(5)]
    p+=[[int(sg[r])*lam[r]**k for r in range(5)] for k in range(m)]
    idx=range(-(m-1),5); p+=[[h[r]*lam[r]**(-i) for r in range(5)] for i in idx]
    tri=[(j,5+k,5+m+(j-k)+m-1) for j in range(5) for k in range(m)]
    return p,tri
def two(x,m,ex=False):
    c=lambda v:F(float(v)).limit_denominator(10**6) if ex else v
    one=F(1) if ex else 1.
    mu,nu=c(np.exp(-abs(x[0])-.02)),c(np.exp(abs(x[1])+.02)); d=[one,one,one,mu,nu]
    V=[[c(z) for z in x[2+5*i:7+5*i]] for i in range(4)]
    p=[[one*(r==j) for r in range(5)] for j in range(3)]
    p+=[[V[k%2][r]*d[r]**(k//2) for r in range(5)] for k in range(m)]
    idx=range(-(m-1),3); p+=[[V[2+i%2][r]*d[r]**(-(i//2)) for r in range(5)] for i in idx]
    tri=[(j,3+k,3+m+(j-k)+m-1) for j in range(3) for k in range(m)]
    return p,tri
def exact(p,tri): return sum(face([p[i] for i in T],[q for i,q in enumerate(p) if i not in T]) for T in tri),len(tri)
mode=sys.argv[1]; t0=time.time(); lim=float(sys.argv[3]); best={}
while time.time()-t0<lim:
    if mode=='five':
        for m in (2,3,4,5):
            if best.get(m,(-9,))[0]>1e-3: continue
            sg=rng.choice([1,-1],5); x0=np.concatenate([rng.normal(0,1,4),rng.normal(0,1,5)])
            f=lambda x:-margin(*five(x,sg,m))
            r=minimize(f,x0,method='Nelder-Mead',options=dict(maxiter=900,adaptive=True))
            if -r.fun>best.get(m,(-9,))[0]:
                best[m]=(-r.fun,)
                if -r.fun>1e-3:
                    e=exact(*five(r.x,sg,m,True)); print('FIVE m',m,'margin',-r.fun,'exact',e,sg.tolist(),r.x.tolist(),flush=True)
                    if e[0]<e[1]: best[m]=(-9,)
    else:
        x0=rng.normal(0,1,22); x0[:2]=abs(x0[:2])
        f=lambda x:-margin(*two(x,6))
        r=minimize(f,x0,method='Nelder-Mead',options=dict(maxiter=4000,adaptive=True))
        if -r.fun>best.get(6,(-9,))[0]:
            best[6]=(-r.fun,)
            if -r.fun>1e-4: print('TWO',-r.fun,[exact(*two(r.x,mm,True)) for mm in(6,9,14,20)],r.x.tolist(),flush=True)
print(mode,'best margins',best)
