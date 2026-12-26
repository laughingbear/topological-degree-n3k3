import numpy as np, itertools, sys
from full import row_ok
from lp import mpow, feas
import full; full.T=20
rng=np.random.default_rng(int(sys.argv[1]))
def score(lam,c,h,rows):
    G=np.diag(lam); best=0; tab={}
    for i in rows:
        for j in range(1,5):
            Bl={j:np.eye(5)[i]}; Bl.update({100+k:np.eye(5)[k] for k in rows if k!=i})
            tab[i,j]=row_ok(G,c,h,Bl,j,j)
    for perm in itertools.permutations(range(1,5)):
        best=max(best,sum(tab[i,j] for i,j in zip(rows,perm)))
    return best
hits=0;hist={}
for trial in range(250):
    typ=rng.integers(3)
    if typ==0: lam=np.sort(np.exp(rng.normal(scale=1,size=5)))
    elif typ==1: l=np.sort(np.exp(rng.normal(scale=1,size=4))); k=rng.integers(4); lam=np.sort(np.r_[l,l[k]])
    else: l=np.sort(np.exp(rng.normal(scale=1,size=3))); lam=np.sort(np.r_[l,l[rng.integers(3)],l[rng.integers(3)]])
    c=rng.choice([-1,1],5)*np.exp(rng.normal(size=5)); h=rng.choice([-1,1],5)*np.exp(rng.normal(size=5))
    rows=sorted(rng.choice(5,4,replace=False))
    s=score(lam,c,h,rows); hist[(typ,s)]=hist.get((typ,s),0)+1
print(sorted(hist.items()))
