# Theorem V on Pak's families (even sublattice) and random views (float, own count)
import numpy as np, json
from itertools import combinations
rng=np.random.default_rng(2)
def arcs_cross(M,a,b,c,d):  # rays in R^3: arcs ab, cd cross
    s=np.linalg.solve(np.c_[M[a],M[b],-M[c]],M[d]) # xa+yb-zc = d  -> xa+yb=zc+d
    return s.min()>0
d=json.load(open('../GRID-7x7-47-members-no-circle.json')); R=np.array(d['rays'],float); R/=np.linalg.norm(R,axis=1)[:,None]; m=[tuple(x) for x in d['members']]
used=set(c for t in m for c in t); n=len(used);N=len(m)
print("47-grid: n",n,"N",N,"3N>=4n",3*N>=4*n,"bound",3*N**3/(64*n*n))
for _ in range(4):
    v=rng.normal(size=4); Q=np.linalg.svd(v[None])[2][1:]; M=R@Q.T; cnt=0;tot=0;self_=0
    for s,t in combinations(m,2):
        k=0
        for e in combinations(s,2):
            for f in combinations(t,2):
                if set(e)&set(f): continue
                k+=arcs_cross(M,*e,*f)
        cnt+=k>0;tot+=k;self_=max(self_,k)
    print("pairs whose sides cross",cnt,"crossings",tot,"max per pair",self_)
