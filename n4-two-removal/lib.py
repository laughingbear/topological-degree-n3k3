# fast degree on C(V,4) and pair-cost tables
import numpy as np, itertools, math
def facets(V):
    F=set()
    for i in range(V):
        for j in range(V):
            a={i,(i+1)%V,j,(j+1)%V}
            if len(a)==4: F.add(tuple(sorted(a)))
    return sorted(F)
FC={}; OR={}
def setup(V):
    if V not in FC:
        FC[V]=np.array(facets(V)); t=np.arange(1,V+1)/V; P=np.stack([t,t**2,t**3,t**4],1); P=P-P.mean(0); OR[V]=np.sign(np.linalg.det(P[FC[V]]))
def deg(C,u):
    V=len(C); setup(V)
    M=C[FC[V]]; d=np.linalg.det(M)*OR[V]
    x=np.linalg.solve(np.transpose(M,(0,2,1)),np.broadcast_to(u,(len(M),4))[...,None])[...,0]
    return int(round(np.sum(np.sign(d)*np.all(x>0,axis=1))))
def single(C,u):
    D=deg(C,u); return D,np.array([D-deg(np.delete(C,j,0),u) for j in range(len(C))])
def pairs(C,u):
    """D, single costs c[j], pair cost matrix P[j,k] = D - deg(C minus j,k)"""
    V=len(C); D,c=single(C,u); P=np.zeros((V,V),int)
    for j in range(V):
        for k in range(j+1,V):
            P[j,k]=P[k,j]=D-deg(np.delete(C,[j,k],0),u)
    return D,c,P
def cyc(V):
    t=np.pi*np.arange(V)/V; s=(-1.0)**np.arange(V)
    return np.stack([s*np.cos(t),s*np.sin(t),s*np.cos(3*t),s*np.sin(3*t)],1)
