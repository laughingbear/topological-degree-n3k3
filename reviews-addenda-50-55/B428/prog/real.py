import numpy as np, sys, time
from scipy.optimize import minimize
from itertools import combinations
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def detn(M):
    M=[list(r) for r in M]; n=len(M); s=1; p=1
    for i in range(n):
        q=next((r for r in range(i,n) if M[r][i]!=0),None)
        if q is None: return 0
        if q!=i: M[i],M[q]=M[q],M[i]; s=-s
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//p
        p=M[i][i]
    return s*M[-1][-1]
def isface(P,T):
    """exact: integer vectors in R^5; T independent and some functional is 0 on T, >0 on all others.
    2-dim quotient: coordinates via pairs of extra basis vectors e_r,e_s : x -> (det(T,x,e_s), det(T,e_r,x)) with det(T,e_r,e_s)!=0"""
    T=list(T);B=[P[t] for t in T]; E=[[int(i==j) for j in range(5)] for i in range(5)]
    for r,s in combinations(range(5),2):
        if detn(B+[E[r],E[s]])!=0: break
    else: return False
    Q=[(detn(B+[P[x],E[s]]),detn(B+[E[r],P[x]])) for x in range(len(P)) if x not in T]
    if any(q==(0,0) for q in Q): return False
    cr=lambda a,b:a[0]*b[1]-a[1]*b[0]; dt=lambda a,b:a[0]*b[0]+a[1]*b[1]
    # open half plane iff there is an extreme ray q0 with all others counterclockwise within <180
    return any(all(cr(q,x)>0 or (cr(q,x)==0 and dt(q,x)>0) for x in Q) for q in Q)
def solve(N,Ts,seed,it=3000,half=True):
    rng=np.random.default_rng(seed); m=len(Ts)
    Z=np.zeros((m,N),bool)
    for t,T in enumerate(Ts): Z[t,list(T)]=True
    x0=rng.normal(size=(N+m)*5)*1.0
    X=x0.reshape(-1,5); X[:N,0]=1; X[N:,0]=1.5
    def f(x):
        X=x.reshape(-1,5);P=X[:N];Y=X[N:]
        S=Y@P.T
        G=np.where(Z,S*3,np.minimum(S-1,0))
        g=np.where(Z,S*3,G)
        val=0.5*((np.where(Z,3*S*S,G*G)).sum())+1e-6*(x@x)
        return val,np.concatenate([g.T@Y,g@P]).ravel()+2e-6*x
    r=minimize(f,x0,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=2*it,maxcor=20))
    P=r.x.reshape(-1,5)[:N]
    return P,r.fun
def attempt(name,N,Ts,tries,it=3000,tmax=200):
    t0=time.time();best=0
    pr=[frozenset(p) for T in Ts for p in combinations(T,2)]; assert len(set(pr))==len(pr)
    for s in range(tries):
        P,v=solve(N,Ts,s,it)
        P=P/np.abs(P).max(1,keepdims=True)
        I=[[int(round(1e6*c)) for c in p] for p in P]
        c=sum(isface(I,T) for T in Ts)
        if c>best:
            best=c; B=I
        if best==len(Ts) or time.time()-t0>tmax: break
    # pointedness + every point extreme is implied when each point is on a face; common half space: sum of functionals
    print(name,"N",N,"faces",best,"/",len(Ts),"tries",s+1,"sec",round(time.time()-t0),flush=True)
    if best==len(Ts): open("cert_"+name+".txt","w").write(repr((B,Ts)))
    return best
def latin(tab):
    m=len(tab); return 3*m,[(i,m+j,2*m+tab[i][j]) for i in range(m) for j in range(m)]
def grid(K,M): return 2*(K+M)-1,[(j,K+k,K+M+j+k) for j in range(K) for k in range(M)]
sts9=[(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(1,5,6),(2,3,7),(0,5,7),(1,3,8),(2,4,6)]
sts7=[tuple(sorted(((i)%7,(i+1)%7,(i+3)%7))) for i in range(7)]
if __name__=="__main__":
    attempt("STS7",7,sts7,200)
    attempt("Z3",*latin([[(i+j)%3 for j in range(3)] for i in range(3)]),200)
    attempt("G3x3",*grid(3,3),200)
    attempt("Z4",*latin([[(i+j)%4 for j in range(4)] for i in range(4)]),400)
    attempt("V4",*latin([[i^j for j in range(4)] for i in range(4)]),400)
    attempt("STS9",9,sts9,400)
    attempt("Z5",*latin([[(i+j)%5 for j in range(5)] for i in range(5)]),400)
    attempt("G4x4",*grid(4,4),300)
    attempt("G4x5",*grid(4,5),300)
