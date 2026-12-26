import numpy as np
from lp import feas, mpow
from full import row_ok
import full
rng=np.random.default_rng(2)
pats={0:[1,-1,-1,1,1],2:[1,1,-1,1,1],4:[1,1,-1,-1,1]}
for p,pat in pats.items():
    best=0
    for trial in range(1500):
        lam=np.sort(np.exp(rng.normal(scale=.8,size=5))); G=np.diag(lam)
        c=np.array(pat)*np.exp(rng.normal(size=5)); 
        # h: try h = G^{j0} c * small perturbation so that some row j0 has q ~ f
        j0=int(rng.integers(0,6)); h=mpow(G,j0)@c*np.exp(rng.normal(scale=.2,size=5))
        rowsidx=[i for i in range(5) if i!=p]
        # assign labels j=1..4 to rows in eigen order (one choice) 
        B={j+1:np.eye(5)[i] for j,i in enumerate(rowsidx)}
        g=[j for j in B if row_ok(G,c,h,B,j,j)]
        best=max(best,len(g))
        if len(g)==4: break
    print("non-row pos",p,"best #rows",best,"trial",trial)
