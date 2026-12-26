import numpy as np, itertools
from full import row_ok
from lp import mpow
rng=np.random.default_rng(4)
pats={0:[1,-1,-1,1,1],2:[1,1,-1,1,1],4:[1,1,-1,-1,1]}
for p,pat in pats.items():
    hit=None
    for trial in range(400):
        lam=np.sort(np.exp(rng.normal(scale=1.0,size=5))); G=np.diag(lam)
        c=np.array(pat)*np.exp(rng.normal(size=5))
        hs=np.array(pat)*np.exp(rng.normal(size=5)) if trial%2 else mpow(G,int(rng.integers(0,5)))@c*np.exp(rng.normal(scale=.3,size=5))
        rows=[i for i in range(5) if i!=p]
        B={i:np.eye(5)[i] for i in rows}
        # table: row i with label j: B must be keyed by label; positivity on other b's is label-free
        tab={}
        for i in rows:
            for j in range(1,5):
                Bl={j:np.eye(5)[i]}; Bl.update({100+k:np.eye(5)[k] for k in rows if k!=i})
                tab[i,j]=row_ok(G,c,hs,Bl,j,j)
        for perm in itertools.permutations(range(1,5)):
            if all(tab[i,j] for i,j in zip(rows,perm)): hit=(trial,perm,lam,c,hs);break
        if hit: break
    print("non-row pos",p,"4-row hit:",None if not hit else (hit[0],hit[1]))
    if hit: np.save(f"hit{p}.npy",np.r_[hit[2],hit[3],hit[4]])
