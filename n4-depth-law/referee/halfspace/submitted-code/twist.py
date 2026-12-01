# S(U) := sum over faces T inside U of (-1)^(|T|-1) w_T  (w_G = s_G for facets).  Check S(U) = deg(C) - deg(C with U negated) for ALL small U,
# and the largest S(U) for |U| = 2, 3 against f_b(|U|) (adjacent / non-adjacent separately).
import itertools, sys, json, math, collections, numpy as np
from loc import facets, cyc
rng=np.random.default_rng(6)
maps={k:np.array(v,float) for k,v in json.load(open('maps.json')).items()}; maps['cyc9']=np.array(cyc(9)); maps['cyc11']=np.array(cyc(11)); maps['cyc13']=np.array(cyc(13))
for V in (9,10,11,12): maps[f'rnd{V}']=rng.standard_normal((V,4))
for name,C in maps.items():
    C=C/np.linalg.norm(C,axis=1)[:,None]; V=len(C); b=(V-3)//2; F=facets(V); Fs=[frozenset(G) for G in F]; FA=np.array(F)
    def setup(C):
        return np.array([np.linalg.inv(C[list(G)].T) for G in F]), np.array([np.sign(np.linalg.det(C[list(G)].T)) for G in F]).astype(int)
    Minv,S=setup(C)
    def n0(u,mask=None,Mi=Minv,Sg=S):
        ins=(np.einsum('fij,j->fi',Mi,u)>0).all(1)
        if mask is not None: ins&=mask
        return int((Sg*ins).sum())
    deg=n0(rng.standard_normal(4))
    if deg<0: C[:,0]*=-1; Minv,S=setup(C); deg=-deg
    faces=set()
    for G in F:
        for r in (1,2,3,4):
            for T in itertools.combinations(sorted(G),r): faces.add(T)
    wc={}
    def w(T):
        if T not in wc:
            if len(T)==4: wc[T]=int(S[Fs.index(frozenset(T))])
            else:
                mask=np.array([set(T)<=G for G in Fs]); wc[T]=n0(C[list(T)].sum(0)+1e-4*rng.standard_normal(4),mask)
        return wc[T]
    def Sof(U): return sum((-1)**(r-1)*w(T) for r in (1,2,3,4) for T in itertools.combinations(U,r) if T in faces)
    adj=lambda x,y:(x-y)%V in (1,V-1)
    # identity check on random subsets
    okc=0;tot=0
    for _ in range(25):
        U=tuple(sorted(rng.choice(V,rng.integers(1,6),replace=False).tolist())); C2=C.copy(); C2[list(U)]*=-1; Mi2,S2=setup(C2)
        d2=n0(rng.standard_normal(4),None,Mi2,S2); tot+=1; okc+= (Sof(U)==deg-d2)
    mx={}
    for x,y in itertools.combinations(range(V),2):
        k='adj' if adj(x,y) else 'non'; s=Sof((x,y)); mx[k]=max(mx.get(k,-99),s)
    m3=max(Sof(T) for T in itertools.combinations(range(V),3))
    wv=[w((v,)) for v in range(V)]
    print(f"{name}: V {V} b {b} deg {deg} | S(U)=deg-deg(twist): {okc}/{tot} | w_v {min(wv)}..{max(wv)} | max S pairs non-adj {mx['non']} adj {mx['adj']} (f=2b-1={2*b-1}) | max S triples {m3} (f=3b-3={3*b-3})",flush=True)
