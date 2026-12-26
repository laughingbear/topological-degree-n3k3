# Z5 pattern with cyclic symmetry 1+rot(2pi/5)+rot(4pi/5)
import time
from real import *
c,s=np.cos,np.sin; th=2*np.pi/5
def rot(k):
    M=np.eye(5)
    for b,f in ((1,1),(3,2)):
        a=th*f*k; M[b:b+2,b:b+2]=[[c(a),-s(a)],[s(a),c(a)]]
    return M
G=[rot(k) for k in range(5)]; GG=np.array(G)
def run(alpha,seed):
    beta=(1-alpha)%5
    reps=[(0,5+j,10+(beta*j)%5) for j in range(5)]
    rng=np.random.default_rng(seed); Z=np.zeros((5,15),bool)
    for t,T in enumerate(reps): Z[t,list(T)]=True
    def f(x):
        X=x.reshape(8,5);P=np.concatenate([np.einsum('kij,j->ki',GG,X[g]) for g in range(3)]);Y=X[3:]
        S=Y@P.T; g=np.where(Z,9*S,np.minimum(S-1,0)); v=.5*np.where(Z,9*S*S,np.minimum(S-1,0)**2).sum()
        dP=g.T@Y; gx=np.array([np.einsum('kij,ki->j',GG,dP[5*a:5*a+5]) for a in range(3)])
        return v,np.concatenate([gx,g@P]).ravel()
    x0=rng.normal(size=40); x0[[0,5,10]]=1; x0[15::5]=1.5
    r=minimize(f,x0,jac=True,method='L-BFGS-B',options=dict(maxiter=3000,maxfun=6000))
    X=r.x.reshape(8,5);P=np.concatenate([np.einsum('kij,j->ki',GG,X[g]) for g in range(3)])
    Ts=[(i,5+j,10+(alpha*i+beta*j)%5) for i in range(5) for j in range(5)]
    I=[[int(round(1e7*v)) for v in p/np.abs(p).max()] for p in P]
    return sum(isface(I,T) for T in Ts),r.fun,I,Ts
for al in (2,3,4):
    b=max((run(al,s) for s in range(150)),key=lambda t:t[0])
    print("alpha",al,"best exact faces",b[0],flush=True)
    if b[0]==25:
        assert len({frozenset(p) for T in b[3] for p in combinations(T,2)})==75
        open("cert_Z5.txt","w").write(repr(b[2:])); print([[round(v/1e7,3) for v in b[2][i]] for i in (0,5,10)])
