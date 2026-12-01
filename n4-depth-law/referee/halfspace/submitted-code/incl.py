# Test: for a hyperplane through 3 vectors (or ANY generic hyperplane) with U = vertices on the positive side,
#   deg = sum over nonempty faces T inside U of (-1)^(|T|-1) * w_T ,   w_T = link degree of the face T
import itertools, sys, json, math, collections, numpy as np
from loc import facets, cyc
rng=np.random.default_rng(4)
maps={k:np.array(v,float) for k,v in json.load(open('maps.json')).items()}; maps['cyc9']=np.array(cyc(9)); maps['cyc11']=np.array(cyc(11))
for V in (9,10,11,12): maps[f'rnd{V}']=rng.standard_normal((V,4))
tot=collections.Counter(); bad=[]
for name,C in maps.items():
    C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V); Fs=[frozenset(G) for G in F]
    Minv=np.array([np.linalg.inv(C[list(G)].T) for G in F]); S=np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F]).astype(int)
    def n0(u,mask=None):
        ins=(np.einsum('fij,j->fi',Minv,u)>0).all(1)
        if mask is not None: ins&=mask
        return int((S*ins).sum())
    deg=n0(rng.standard_normal(4)); assert deg==n0(rng.standard_normal(4))
    faces=set()
    for G in F:
        for r in (1,2,3,4):
            for T in itertools.combinations(sorted(G),r): faces.add(T)
    wcache={}
    def w(T):
        if T not in wcache:
            mask=np.array([set(T)<=G for G in Fs]); vals=set()
            for _ in range(3):
                u=C[list(T)].sum(0)+1e-4*rng.standard_normal(4); vals.add(n0(u,mask))
            wcache[T]=vals
        return wcache[T]
    # hyperplanes: through 3 vectors, plus random generic ones
    hyps=[('3pt',h) for h in itertools.combinations(range(V),3)]+[('gen',None)]*150
    res=collections.Counter(); amb=0
    for kind,hp in hyps:
        if kind=='3pt':
            _,_,vt=np.linalg.svd(C[list(hp)]); l=vt[-1]; vals=C@l; vals[list(hp)]=0
        else:
            l=rng.standard_normal(4); vals=C@l
        for sgn in (1,-1):
            U=[i for i in range(V) if sgn*vals[i]>1e-12]; h=len(U)
            if h==0 or h>5: continue
            s=0; ok=True
            for r in (1,2,3,4):
                for T in itertools.combinations(U,r):
                    if T in faces:
                        ww=w(T)
                        if len(ww)>1:
                            if r<4: ok=False
                            # facet inside U: evaluate at a common flag point instead
                        s+=(-1)**(r-1)*(min(ww) if len(ww)==1 else 0)
            if not ok: amb+=1; continue
            # facets inside U have u-dependent term; only compare when no facet lies inside U
            hasfacet=any(G<=set(U) for G in Fs)
            if hasfacet: res[(kind,h,'facet-in-U skipped')]+=1; continue
            res[(kind,h,s==deg)]+=1
            if s!=deg and len(bad)<5: bad.append((name,kind,hp,U,s,deg))
    print(name,'deg',deg,dict(sorted(res.items(),key=str)),'ambiguous',amb,flush=True)
print('examples of failure:',bad)
