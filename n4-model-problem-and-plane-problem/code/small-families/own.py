# every pair (p,q) gets its own hub: how many different pairs can lie on the curve at all? usage n seconds seed half(0/1)
import numpy as np,time,sys,collections
from slp import *; from exact import *
n=int(sys.argv[1]);T=float(sys.argv[2]);rng=np.random.default_rng(int(sys.argv[3]))
t0=time.time();H=collections.Counter();b=0;c=0
while time.time()-t0<T:
    pat=[(i,j,i*n+j) for i in range(n) for j in range(n)]
    z,w=solve(n,n,n*n,pat,rng,delta=.002);c+=1
    p,q,X=fromfloat(n,n,n*n,z)
    k=sum(member(p,q,X,*a) is not None for a in pat);H[k]+=1
    if k>b: b=k;print(n,'own hubs',k,'of',n*n,'start',c,round(time.time()-t0),flush=True);np.save(f'own{n}_{k}.npy',z)
print(n,c,sorted(H.items())[-6:])
