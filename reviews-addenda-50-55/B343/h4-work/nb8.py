# edge-degree statistics of neighbourly 8-corner shapes (exact determinants, random points near the moment curve)
import random, itertools
from fractions import Fraction
def det(M):
    M=[list(r) for r in M]; n=len(M); d=1; 
    M=[[Fraction(x) for x in r] for r in M]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
def facets(P):
    n=len(P); F=[]
    for T in itertools.combinations(range(n),4):
        s=set()
        for x in range(n):
            if x in T: continue
            d=det([[1]+list(P[i]) for i in T]+[[1]+list(P[x])]); assert d!=0
            s.add(d>0)
        if len(s)==1: F.append(T)
    return F
random.seed(1); seen={}
for trial in range(400):
    P=[]
    for i in range(8):
        t=random.uniform(-3,3)
        P.append(tuple(int(1000*(t**k+random.uniform(-0.6,0.6)*(k>1))) for k in range(1,5)))
    F=facets(P)
    if len(F)!=8*5//2*1 and len(F)!=20: continue
    deg={}
    for T in F:
        for a,b in itertools.combinations(T,2): deg[(a,b)]=deg.get((a,b),0)+1
    if len(deg)!=28: continue
    ds=tuple(sorted(deg.values()))
    key=tuple(sorted({k:ds.count(k) for k in set(ds)}.items()))
    seen[key]=seen.get(key,0)+1
for k,v in seen.items(): print("degree counts",k,"E4 =",dict(k).get(4,0),"found",v)
