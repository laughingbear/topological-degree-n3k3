# Setting checks: facets, orientation convention, independence of u, Lemma W, A1, A2 (inputs), on random maps
import numpy as np, itertools, sys
from core import *
rng=np.random.default_rng(101)
for V in range(5,13):
    F=oriented_facets(V); A=authors_order(V)
    assert len(F)==V*(V-3)//2 and set(map(frozenset,F))==set(A)
    rel={perm_sign([list(G).index(k) for k in A[frozenset(G)]]) for G in F}
    nadj=sum(1 for G in F if any(all(((i+t)%V) in G for t in range(4)) for i in range(V)))
    print(f"V={V}: {len(F)} Gale facets (= V(V-3)/2); authors' ordering (i,i+1,j,j+1) vs my propagated coherent orientation: relative sign {rel};"
          f" facets with ADJACENT pairs {{i..i+3}}: {nadj}")
# independence of u, Lemma W, A1, A2
bad=0; n=0; maxw={}
for V in range(5,13):
    b=bof(V)
    for it in range(300):
        C=rng.standard_normal((V,4))
        if it%3==0: C=C*np.exp(rng.standard_normal((V,1)))+rng.standard_normal(4)*rng.uniform(0,2)
        E=[Ev(C,rng=rng) for _ in range(3)]
        d=[e.deg() for e in E]; w1=[e.all_w1() for e in E]; w2=[e.all_w2() for e in E]
        if len(set(d))>1 or not (w1[0]==w1[1]).all() or not (w1[0]==w1[2]).all() or not (w2[0]==w2[1]).all(): bad+=1
        maxw[V]=max(maxw.get(V,0),abs(w1[0]).max())
        assert abs(w1[0]).max()<=b, ("Lemma W violated",V)
        # A1 for U={x}, {x,y}
        x,y=rng.choice(V,2,replace=False)
        Cx=C.copy(); Cx[x]*=-1; Cxy=Cx.copy(); Cxy[y]*=-1
        assert d[0]-Ev(Cx,rng=rng).deg()==w1[0][x]
        assert d[0]-Ev(Cxy,rng=rng).deg()==w1[0][x]+w1[0][y]-w2[0][x,y]
        assert Ev(Cx,rng=rng).all_w1()[y]==w1[0][y]-w2[0][x,y]
        n+=1
print("random maps",n,"| u-dependence failures",bad,"| A1 (U={x},{x,y}, link form) ok | max |w_v| by V:",maxw,"(b =",{V:bof(V) for V in range(5,13)},")")
