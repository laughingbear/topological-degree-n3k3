# Sign-flip law (claim D): for sigma in {+-1}^V, deg(C^sigma) = sum_G t_G [sigma|_G = e_G], t_G = s_G*prod(e_G), e_G = sign pattern of u in basis C_G.
# Checks (i) the formula against a direct degree computation of the flipped map, (ii) mean over all sigma = (F+ - F- - 4X)/16, (iii) deg(-sigma)=deg(sigma).
import numpy as np, itertools, json, sys
from fr import cyc, facets, deg
rng=np.random.default_rng(3)
maps={k:np.array(v,float) for k,v in json.load(open('maps.json')).items()}
tests={'cyc9':cyc(9),'cyc11':cyc(11),'rnd9':rng.standard_normal((9,4)),'rnd10':rng.standard_normal((10,4)),'V10_d4':maps['V10_d4_6cuts'],'V11_d8':maps['V11_d8']}
for name,C in tests.items():
    V=len(C); F=facets(V); M=np.array([C[list(G)].T for G in F]); s=np.sign(np.linalg.det(M))
    u=rng.standard_normal(4); lam=np.linalg.solve(M,np.broadcast_to(u,(len(F),4))[...,None])[...,0]; e=np.sign(lam)
    neg=(e<0).sum(1); nk=[int(s[neg==k].sum()) for k in range(5)]; t=s*e.prod(1); G=np.array(F)
    degs={}
    for bits in itertools.product([1,-1],repeat=V):
        sg=np.array(bits); degs[bits]=int((t*(sg[G]==e).all(1)).sum())
    sym=all(degs[b]==degs[tuple(-x for x in b)] for b in degs)
    ok=True
    for _ in range(40):
        sg=rng.choice([1,-1],V); ok&=(degs[tuple(sg.tolist())]==deg(C*sg[:,None],rng))
    vals=np.array(list(degs.values()))
    print(f"{name}: n_k={nk} F+-F-={int(s.sum())} X={nk[1]} | mean over 2^V flips {vals.mean():.6f} vs (F+-F--4X)/16 = {(s.sum()-4*nk[1])/16:.6f} | formula = direct degree on 40 random flips: {ok} | deg(-s)=deg(s): {sym} | max |deg| {abs(vals).max()}")
