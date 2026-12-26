import numpy as np
from e3 import count, mpow
rng=np.random.default_rng(21); sets=[]
for _ in range(300):
    m,rho=rng.uniform(.3,3,2); GW=np.diag([-m,rho]); cW=rng.normal(size=2); j0=int(rng.integers(-4,5))
    hW=mpow(GW,j0)@np.diag(np.exp(rng.normal(scale=.4,size=2)))@cW
    g=count(GW,cW,hW)
    if g:
        ok_mid = (1<m<rho) or (rho<m<1)
        sets.append((tuple(g),ok_mid))
print("nonempty:",len(sets)," all have m strictly between 1 and rho:",all(o for _,o in sets))
print("sizes:",sorted(set(len(g) for g,_ in sets))," 2-sets differ by 2:",all(g[1]-g[0]==2 for g,_ in sets if len(g)==2))
