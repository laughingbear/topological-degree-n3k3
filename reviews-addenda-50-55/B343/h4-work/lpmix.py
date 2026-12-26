# LP: can the cyclic j-edge totals be met by planar sets with hull != 4 ?
import sys, itertools, numpy as np
from scipy.optimize import linprog
from planar import chained, jvec
from cyc import cyc_edge_vec
V=int(sys.argv[1]); N=V-2; maxnz=int(sys.argv[2]) if len(sys.argv)>2 else 2
target=None
for g in range(0,(V-1)//2+ (0 if V%2 else 0)):
    pass
# total over all edges
tot=np.zeros((N-2)//2+1)
for b in range(1,V):
    tot+=np.array(cyc_edge_vec(V,0,b))
tot=tot*V/2  # each edge counted from a=0 over b; all edges = V/2 * star sum
cat=[]
def comps(n,k,nz):
    # put n points into k sides, at most nz nonzero
    for sup in itertools.combinations(range(k),nz):
        for parts in itertools.product(range(1,n+1),repeat=nz):
            if sum(parts)==n:
                s=[0]*k
                for i,p in zip(sup,parts): s[i]=p
                yield tuple(s)
seen=set()
for h in list(range(3,9))+[N]:
    n=N-h
    if n<0: continue
    for nz in range(0 if n==0 else 1,min(maxnz,h)+1):
        if n==0 and nz>0: break
        for s in (comps(n,h,nz) if n>0 else [tuple([0]*h)]):
            # canonical up to rotation/reflection
            rots=[s[i:]+s[:i] for i in range(h)]; rots+= [tuple(reversed(r)) for r in rots]
            c=min(rots)
            if (h,c) in seen: continue
            seen.add((h,c)); cat.append((h,c))
vecs=[np.array(jvec(chained(h,list(s)))) for h,s in cat]
A=np.array(vecs).T
cost=np.array([1.0 if h==4 else 0.0 for h,s in cat])
res=linprog(cost,A_eq=A,b_eq=tot,bounds=[(0,None)]*len(cat),method='highs')
E=V*(V-1)//2
print("V",V,"types",len(cat),"status",res.status,"min hull-4 count",res.fun if res.status==0 else None,"of",E)
if res.status==0:
    for (h,s),x in zip(cat,res.x):
        if x>1e-7: print(" ",h,s,round(x,4))
