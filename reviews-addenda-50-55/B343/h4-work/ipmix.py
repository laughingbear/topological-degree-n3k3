# integer version: one planar type per gap class of the circulant K_V (V odd), no hull 4
import sys, itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from planar import chained, jvec
from cyc import cyc_edge_vec
V=int(sys.argv[1]); N=V-2; maxnz=int(sys.argv[2]); hmax=int(sys.argv[3])
assert V%2==1
classes=(V-1)//2
star=np.zeros((N-2)//2+1)
for b in range(1,V): star+=np.array(cyc_edge_vec(V,0,b))
target=star/2   # sum over classes of the class vector (each vertex has 2 edges per class)
def comps(n,k,nz):
    for sup in itertools.combinations(range(k),nz):
        for parts in itertools.product(range(1,n+1),repeat=nz):
            if sum(parts)==n:
                s=[0]*k
                for i,p in zip(sup,parts): s[i]=p
                yield tuple(s)
cat=[];seen=set()
for h in list(range(3,hmax+1))+[N]:
    n=N-h
    if n<0: continue
    rng=[0] if n==0 else range(1,min(maxnz,h)+1)
    for nz in rng:
        for s in (comps(n,h,nz) if n>0 else [tuple([0]*h)]):
            rots=[s[i:]+s[:i] for i in range(h)]; rots+=[tuple(reversed(r)) for r in rots]
            c=min(rots)
            if (h,c) in seen: continue
            seen.add((h,c)); cat.append((h,c))
cat=[t for t in cat if t[0]!=4]
A=np.array([jvec(chained(h,list(s))) for h,s in cat]).T
A2=np.vstack([A,np.ones(len(cat))])
b2=np.concatenate([target,[classes]])
res=milp(np.zeros(len(cat)),constraints=LinearConstraint(A2,b2,b2),integrality=np.ones(len(cat)),bounds=Bounds(0,classes))
print("V",V,"classes",classes,"types",len(cat),"status",res.status,res.message)
if res.status==0:
    for (h,s),x in zip(cat,res.x):
        if x>0.5: print("  hull",h,"chains",s,"x",int(round(x)))
import json
if res.status==0:
    sol=[[h,list(s),int(round(x))] for (h,s),x in zip(cat,res.x) if x>0.5]
    json.dump({"V":V,"solution":sol},open(f"mix_V{V}.json","w"))
