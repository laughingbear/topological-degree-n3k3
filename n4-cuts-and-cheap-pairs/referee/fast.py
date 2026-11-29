"""Referee's floating-point evaluator (numpy) for searches; every reported map is re-checked in exact arithmetic."""
import numpy as np, itertools
_F={}
def facets(n):
    if n not in _F:
        L=[(i,(i+1)%n,j,(j+1)%n) for i in range(n) for j in range(i+2,n) if (j+1)%n!=i]
        _F[n]=np.array(L)
    return _F[n]
def deg(C,u):
    M=C[facets(len(C))]; d=np.linalg.det(M)
    x=np.linalg.solve(np.transpose(M,(0,2,1)),np.broadcast_to(u,(len(M),4))[...,None])[...,0]
    return int(np.sum(np.sign(d)*np.all(x>0,axis=1))), float(np.min(np.abs(x)))
def costs(C,u):
    V=len(C); D,m=deg(C,u); a=[]
    for j in range(V):
        keep=[x for x in range(V) if x!=j and x!=(j+1)%V]; Dj,mj=deg(C[keep],u); a.append(D-Dj); m=min(m,mj)
    a=np.array(a)
    return (D,a,m) if D>=0 else (-D,-a,m)
_T={}
def cuts(C):
    V=len(C)
    if V not in _T: _T[V]=np.array(list(itertools.combinations(range(V),3)))
    T=_T[V]; A,B,Cc=C[T[:,0]],C[T[:,1]],C[T[:,2]]
    # h = generalised cross product: h.x = det(A,B,Cc,x)
    M=np.stack([A,B,Cc],1)                     # (t,3,4)
    h=np.stack([(-1)**(k+1)*np.linalg.det(np.delete(M,k,2)) for k in range(4)],1)   # sign convention irrelevant
    S=np.sign(C@h.T).T                          # (t,V)
    best=0; r=np.arange(len(T))
    for f in itertools.product((1,-1),repeat=3):
        S2=S.copy(); S2[r,T[:,0]]=f[0]; S2[r,T[:,1]]=f[1]; S2[r,T[:,2]]=f[2]
        best=max(best,int(np.max(np.sum(S2!=np.roll(S2,-1,1),1))))
    return best
def minminor(C):
    V=len(C); I=np.array(list(itertools.combinations(range(V),4))); return float(np.min(np.abs(np.linalg.det(C[I]))))
