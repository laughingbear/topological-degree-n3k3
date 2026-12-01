import itertools, json, collections, numpy as np
from loc import facets, cyc
rng=np.random.default_rng(8)
maps={k:np.array(v,float) for k,v in json.load(open('maps.json')).items()}
for V in (9,11,13): maps[f'cyc{V}']=np.array(cyc(V))
# even-V maps of degree D from cyclic by inserting a vertex on an edge (perturbed)
for V in (9,11,13):
    C=np.array(cyc(V)); k=3; new=0.5*C[k]+0.5*C[k+1]+0.02*rng.standard_normal(4); maps[f'ins{V+1}']=np.vstack([C[:k+1],new,C[k+1:]])
tab=collections.Counter(); tabadj=collections.Counter()
for name,C in maps.items():
    C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V); Fs=[frozenset(G) for G in F]
    Minv=np.array([np.linalg.inv(C[list(G)].T) for G in F]); S=np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F]).astype(int)
    def n0(u,mask=None):
        ins=(np.einsum('fij,j->fi',Minv,u)>0).all(1)
        if mask is not None: ins&=mask
        return int((S*ins).sum())
    deg=n0(rng.standard_normal(4)); sg=1 if deg>=0 else -1
    def w(T):
        mask=np.array([set(T)<=G for G in Fs]); return sg*n0(C[list(T)].sum(0)+1e-4*rng.standard_normal(4),mask)
    wv=[w((v,)) for v in range(V)]; loc=collections.Counter()
    for x,y in itertools.combinations(range(V),2):
        a=(x-y)%V in (1,V-1); we=w((x,y))
        for p,q in ((x,y),(y,x)):
            (tabadj if a else tab)[(b-wv[p],we if not a else b-we)]+=1
            if not a and wv[p]==b: loc[we]+=1
    print(name,'V',V,'deg',abs(deg),'b',b,'w_v',wv,'| edge windings at vertices with w=b (non-adjacent):',dict(loc))
print('NON-ADJACENT  (b - w_y, w_xy): count');  print(sorted(tab.items()))
print('ADJACENT  (b - w_y, b - w_xy): count'); print(sorted(tabadj.items()))
