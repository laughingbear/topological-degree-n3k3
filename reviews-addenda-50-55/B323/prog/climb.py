import numpy as np, itertools, sys
from lp import feas, mpow
T=20
rng=np.random.default_rng(int(sys.argv[1])); p=int(sys.argv[2])
pats={0:[1,-1,-1,1,1],2:[1,1,-1,1,1],4:[1,1,-1,-1,1]}
pat=np.array(pats[p]); rows=[i for i in range(5) if i!=p]
def delta(lam,c,h,i,j):
    G=np.diag(lam); E=np.eye(5)
    eqs=[E[i],c,mpow(G,-j)@h]
    ine=[E[k] for k in rows if k!=i]+[mpow(G,t)@c for t in range(-T,T+1) if t]+[mpow(G,-j-s)@h for s in range(-T,T+1) if s]
    return feas(eqs,ine,5)
def obj(x):
    lam=np.exp(np.cumsum(np.abs(x[:5]))-2); c=pat*np.exp(x[5:10]); h=pat*np.exp(x[10:15])
    D={(i,j):delta(lam,c,h,i,j) for i in rows for j in range(1,5)}
    best=-1e9;bp=None
    for perm in itertools.permutations(range(1,5)):
        v=sum(min(D[i,j],0.0)*1e3+min(D[i,j],1e-3) for i,j in zip(rows,perm))
        if v>best: best,bp=v,perm
    return best,bp,min(D[i,j] for i,j in zip(rows,bp))
x=rng.normal(size=15)*.5; x[:5]=np.abs(x[:5])+.3
f,bp,m=obj(x); step=.3
for it in range(500):
    y=x+rng.normal(size=15)*step
    g,gp,gm=obj(y)
    if g>f: x,f,bp,m=y,g,gp,gm
    if it%100==99: step*=.7
    if m>1e-6: break
print("p",p,"seed",sys.argv[1],"obj",f,"perm",bp,"min row margin",m,"iters",it)
if m>1e-6: np.save(f"climb_hit_p{p}.npy",x)
