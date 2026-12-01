# Ordered form: for a half-space set U (|U|=h) is there an ordering x_1..x_h with  w_{x_r}(C^{(x_1..x_{r-1})}) <= b-(r-1) for all r ?
# increments: S(U'+x)-S(U').   Also: over ALL orderings, the max increment at step r.
import itertools, json, collections, numpy as np
from loc import facets, cyc
rng=np.random.default_rng(9)
maps={k:np.array(v,float) for k,v in json.load(open('maps.json')).items()}
for V in (9,11): maps[f'cyc{V}']=np.array(cyc(V))
for name,C in maps.items():
    C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V); FA=np.array(F)
    def degof(C):
        M=np.array([C[list(G)].T for G in F]); u=rng.standard_normal(4); lam=np.linalg.solve(M,np.broadcast_to(u,(len(F),4))[...,None])[...,0]
        return int((np.sign(np.linalg.det(M))*(lam>0).all(1)).sum())
    d0=degof(C); sg=1 if d0>=0 else -1; cache={}
    def S(U):
        U=tuple(sorted(U))
        if U not in cache:
            C2=C.copy(); C2[list(U)]*=-1; cache[U]=sg*(d0-degof(C2))
        return cache[U]
    good=0; tot=0; worst=collections.Counter(); anyorder=0
    for hp in itertools.combinations(range(V),3):
        _,_,vt=np.linalg.svd(C[list(hp)]); l=vt[-1]; vals=C@l; vals[list(hp)]=0
        for s in (1,-1):
            U=[i for i in range(V) if s*vals[i]>1e-12]; h=len(U)
            if not (2<=h<=b) or h>5: continue
            tot+=1; ok_any=False; ok_all=True
            for perm in itertools.permutations(U):
                inc=[S(perm[:r+1])-S(perm[:r]) if r else S(perm[:1]) for r in range(h)]
                ok=all(inc[r]<=b-r for r in range(h)); ok_any|=ok; ok_all&=ok
                for r in range(h): worst[r]=max(worst[r],inc[r]-(b-r))
            good+=ok_any; anyorder+=ok_all
    print(name,'V',V,'b',b,'deg',abs(d0),'| half-space sets tested',tot,'| some ordering has all increments <= b-(r-1):',good,'| every ordering:',anyorder,'| worst (increment - allowed) by step:',dict(worst),flush=True)
