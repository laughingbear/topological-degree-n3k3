# (U) checked on every cell of the arrangement cut out on a hyperplane H=(v,a,b) by the facet cones (float, vertex-neighbourhood enumeration)
import itertools, sys, json, numpy as np
def facets(V):
    return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def check(C, only=None):
    C=np.array(C,float); C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V)
    Minv=np.array([np.linalg.inv(C[list(G)].T) for G in F]); S=np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F])
    normals=[]
    for G in F:
        for T in itertools.combinations(G,3):
            _,_,vt=np.linalg.svd(C[list(T)]); normals.append(vt[-1])
    normals=np.array(normals); worst={}; exc={}
    for v,a,bb in (itertools.combinations(range(V),3) if only is None else [only]):
        _,_,vt=np.linalg.svd(C[[v,a,bb]]); l=vt[-1]; vals=C@l
        U=[i for i in range(V) if i not in (v,a,bb) and vals[i]>0]; L=[i for i in range(V) if i not in (v,a,bb) and vals[i]<0]
        if len(U)>len(L): U,L=L,U; l=-l
        h=len(U)
        if h<2: continue
        _,_,vt2=np.linalg.svd(l.reshape(1,4)); B=vt2[1:]
        c=normals@B.T; nr=np.linalg.norm(c,axis=1); c=c[nr>1e-9]/nr[nr>1e-9][:,None]
        # dedupe circles
        key=np.round(c*np.sign(c[:,[0]]+1e-12),7); _,idx=np.unique(key,axis=0,return_index=True); c=c[idx]
        ii,jj=np.triu_indices(len(c),1); X=np.cross(c[ii],c[jj]); n=np.linalg.norm(X,axis=1); ok=n>1e-9; X=X[ok]/n[ok][:,None]
        X=np.concatenate([X,-X])
        # tangent frame
        t1=np.cross(X,np.array([0.3,0.5,0.81])); t1/=np.linalg.norm(t1,axis=1)[:,None]; t2=np.cross(X,t1)
        pts=[]
        for eps in (1e-3,1e-4,1e-5):
            for k in range(12):
                th=2*np.pi*(k+0.37)/12; pts.append(X+eps*(np.cos(th)*t1+np.sin(th)*t2))
        D=np.concatenate(pts)@B; D=D/np.linalg.norm(D,axis=1)[:,None]+1e-9*C[U[0]]
        best=10**9; bs=None
        for s in range(0,len(D),20000):
            lam=np.einsum('fij,nj->nfi',Minv,D[s:s+20000]); ins=(lam>0).all(2); cov=ins.sum(1); k=cov.argmin()
            if cov[k]<best: best=int(cov[k]); bs=int((S*ins[k]).sum())
        fb=h*(2*b+1-h)//2; e=best-abs(bs); exc[e]=exc.get(e,0)+1
        if h not in worst or best-fb>worst[h][0]: worst[h]=(best-fb,best,fb,bs,(v,a,bb))
    return worst,exc
if __name__=="__main__":
    maps=json.load(open(sys.argv[1]))
    for name,C in maps.items():
        if len(sys.argv)>2 and name!=sys.argv[2]: continue
        w,e=check(C); print(name,'V',len(C),'worst per h (mincov-f, mincov, f, signed sum, hyperplane):',w,'| histogram of mincov-|deg| over hyperplanes:',dict(sorted(e.items())),flush=True)
