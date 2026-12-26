import numpy as np,time,sys
from slp import *; from exact import *
def Z(n): return [(i,j,(i+j)%n) for i in range(n) for j in range(n)]
rng=np.random.default_rng(int(sys.argv[2])); n=int(sys.argv[1]); T=float(sys.argv[3]); t0=time.time(); bst=0;c=0
import collections; H=collections.Counter()
while time.time()-t0<T:
    pat=Z(n) if n<4 or rng.random()<.5 else [(i,j,i^j) for i in range(4) for j in range(4)]
    pr=rng.permutation(n); pat=[(i,j,pr[x]) for i,j,x in pat]
    z,w=solve(n,n,n,pat,rng); c+=1
    mem=allmembers(*fromfloat(n,n,n,z)); b=best(mem); H[len(b)]+=1
    if len(b)>bst: bst=len(b); print(n,'best',bst,'all',len(mem),'start',c,round(time.time()-t0,1),flush=True); np.save(f'z{n}_{bst}.npy',z)
print(n,c,'starts',sorted(H.items()))
