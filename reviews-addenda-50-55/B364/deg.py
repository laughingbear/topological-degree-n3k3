# own evaluation of the Lean definition shapeDegree on cyclic shapes (exact integers/fractions)
import random
from itertools import combinations
from fractions import Fraction as F
def det(M):
    M=[[F(x) for x in r] for r in M];n=len(M);d=F(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n): M[r][c]-=f*M[i][c]
    return d
sg=lambda x:(x>0)-(x<0)
def facets(X):
    o=[]
    for t in combinations(range(len(X)),4):
        s={sg(det([X[i] for i in t]+[X[x]])) for x in range(len(X)) if x not in t}
        if len(s)==1: o.append(t)
    return o
def degree(X,Fa,C,z):
    w=[sum(c) for c in zip(*X)];d=0
    for t in Fa:
        A=[C[i] for i in t];D=det(A)
        if all(sg(det(A[:k]+[z]+A[k+1:]))==sg(D) for k in range(4)):
            d+=sg(det([X[i] for i in t]+[w]))*sg(D)
    return d
random.seed(1)
for n in (7,8,9):
    X=[[i**k for k in range(5)] for i in range(n)];Fa=facets(X)
    E={e for t in Fa for e in combinations(t,2)}
    best=0;same=True
    for _ in range(60):
        C=[[random.randint(-10**4,10**4) for _ in range(4)] for _ in range(n)]
        ds=[degree(X,Fa,C,[random.randint(-10**4,10**4) for _ in range(4)]) for _ in range(3)]
        same&=len(set(ds))==1;best=max(best,abs(ds[0]))
    print(n,'facets',len(Fa),'= n(n-3)/2',n*(n-3)//2,'all edges',len(E)==n*(n-1)//2,'degree independent of z',same,'largest |d| seen',best,'bound',(1/6-0.0129388/840)*n*n)
