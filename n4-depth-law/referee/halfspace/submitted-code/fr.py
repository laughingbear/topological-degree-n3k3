# Two-views identity tools.  mu(a) = winding number of the planar polygon (a1.C_i, a2.C_i) (a = 2x4 covector frame);
# W(C) = max{ mu(a)*mu(b) : det[a;b] > 0 };  identity 2*deg = mu(a)*mu(b) + J(a,b)  for every frame with det > 0.
import itertools, numpy as np
def cyc(V): return np.array([[(-1)**i*c for c in (np.cos(np.pi*i/V),np.sin(np.pi*i/V),np.cos(3*np.pi*i/V),np.sin(3*np.pi*i/V))] for i in range(V)])
def facets(V): return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def deg(C,rng=None,u=None):
    V=len(C); F=facets(V); M=np.array([C[list(G)].T for G in F])
    if u is None: u=(rng or np.random.default_rng(0)).standard_normal(4)
    lam=np.linalg.solve(M,np.broadcast_to(u,(len(F),4))[...,None])[...,0]
    return int((np.sign(np.linalg.det(M))*(lam>0).all(1)).sum())
def mu(C,A):
    X=np.einsum('mkj,ij->mik',A,C); ang=np.arctan2(X[:,:,1],X[:,:,0])
    d=np.diff(np.concatenate([ang,ang[:,:1]],axis=1),axis=1); d=(d+np.pi)%(2*np.pi)-np.pi
    return np.rint(d.sum(1)/(2*np.pi)).astype(int)
def plk(a,b): return np.array([a[0]*b[1]-a[1]*b[0],a[0]*b[2]-a[2]*b[0],a[0]*b[3]-a[3]*b[0],a[1]*b[2]-a[2]*b[1],a[1]*b[3]-a[3]*b[1],a[2]*b[3]-a[3]*b[2]])
Qm=np.zeros((6,6))
for i,j,s in ((0,5,1),(1,4,-1),(2,3,1)): Qm[i,j]=Qm[j,i]=s
def transversal_anns(Ls):
    """covector frames (2x4) annihilating the common transversals of 4 lines given by Pluecker vectors"""
    A=np.array([Qm@l for l in Ls]); _,_,vt=np.linalg.svd(A); n1,n2=vt[4],vt[5]
    a=n1@Qm@n1; b=2*n1@Qm@n2; c=n2@Qm@n2; ps=[]
    if abs(a)<1e-13:
        ps.append(n1)
        if abs(b)>1e-13: ps.append(-c/b*n1+n2)
    else:
        D=b*b-4*a*c
        if D>=0: ps+= [(-b+sg*np.sqrt(D))/(2*a)*n1+n2 for sg in (1,-1)]
    out=[]
    for p in ps:
        M=np.zeros((4,4)); k=0
        for i in range(4):
            for j in range(i+1,4): M[i,j]=p[k]; M[j,i]=-p[k]; k+=1
        u,s,vt=np.linalg.svd(M); out.append(vt[2:])      # annihilator of the plane = row space complement
    return out
def vreps(C,rng,ns=12,eps=(1e-2,1e-3,1e-4),keep=250):
    V=len(C); Ls=[plk(C[i],C[(i+1)%V]) for i in range(V)]; anns=[]
    for S in itertools.combinations(range(V),4): anns+=transversal_anns([Ls[i] for i in S])
    anns=np.array(anns); fr=[anns[:,None]+e*rng.standard_normal((len(anns),ns,2,4)) for e in eps]
    A=np.concatenate(fr).reshape(-1,2,4); m=mu(C,A); neg=m<0; A[neg]=A[neg][:,::-1]; m=np.abs(m)
    return {int(v):A[m==v][:keep] for v in np.unique(m)}
def W(C,rng,ns=12):
    R=vreps(C,rng,ns); vals=sorted(R,reverse=True); best=-10**9; ab=None
    for a in vals:
        for b in vals:
            if b>a or a*b<=best: continue
            A_=R[a][:80]; B_=R[b][:80]
            Mx=np.concatenate([np.repeat(A_[:,None],len(B_),1),np.repeat(B_[None],len(A_),0)],axis=2)
            if (np.linalg.det(Mx)>0).any(): best=a*b; ab=(a,b)
    return best,ab,vals[0]
