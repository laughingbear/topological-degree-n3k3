# D = #facets with sign != parity of negatives; test D = q+2 sum d_i -8d, independent of u; random and cyclic shapes, exact ints
import random
from itertools import combinations
from fractions import Fraction as Fr
def det(M):
    M=[[Fr(x) for x in r] for r in M];n=len(M);d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None:return 0
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n):M[r][c]-=f*M[i][c]
    return d
sg=lambda x:(x>0)-(x<0)
random.seed(5)
for V,kind in((8,'cyc'),(9,'cyc'),(9,'rnd'),(10,'cyc')):
    X=[[t,t**2,t**3,t**4] for t in range(1,V+1)] if kind=='cyc' else [[random.randint(-99,99) for _ in range(4)] for _ in range(V)]
    w=[[random.randint(-99,99) for _ in range(4)] for _ in range(V)]
    fac=[]
    for T in combinations(range(V),4):
        s={sg(det([[1]+X[t] for t in T]+[[1]+X[e]])) for e in range(V) if e not in T}
        if len(s)==1: fac.append((T,s.pop()*sg(det([w[t] for t in T]))))
    q=sum(s<0 for T,s in fac);res=[]
    for tr in range(4):
        u=[random.randint(-99,99) for _ in range(4)]
        d=0;D=0;di=0
        for T,s in fac:
            B=[w[t] for t in T];b=det(B)
            lam=[sg(det(B[:i]+[u]+B[i+1:])/b) for i in range(4)]
            n=lam.count(-1)
            d+=s*(n==0); D+= s!=(-1)**n
            di+=s*sum(all(lam[j]>0 for j in range(4) if j!=i) for i in range(4))
        res.append((D,d,di,q+2*di-8*d))
    print(V,kind,len(fac),q,res)
