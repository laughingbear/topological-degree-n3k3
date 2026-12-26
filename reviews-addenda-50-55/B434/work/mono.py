# D(P)-D(P-v) = V-3 - #(holes obeying parity-wrong) >=1 ; exact, cyclic / near-cyclic all-edge shapes, several maps
import random
from itertools import combinations
from valid_h import det,sg
random.seed(3)
def fac(X):
    n=len(X);o=[]
    for T in combinations(range(n),4):
        s={sg(det([[1]+X[t] for t in T]+[[1]+X[e]])) for e in range(n) if e not in T}
        if len(s)==1:o.append((T,s.pop()))
    return o
def D(X,w,u):
    c=0
    for T,i in fac(X):
        W=[w[t] for t in T];d=sg(det(W));p=1
        for j in range(4):p*=sg(det(W[:j]+[u]+W[j+1:]))*d
        assert p!=0
        c+= i*d!=p
    return c
lo=99;n=0
for V in (7,8,9,10,11):
    for r in range(4):
        X=[[t,t*t,t**3,t**4] for t in range(1,V+1)]
        w=[[random.randint(-99,99) for _ in range(4)] for _ in X] if r else [[(-1)**t*a for a in x] for t,x in enumerate([[1,t,t*t,t**3] for t in range(1,V+1)])]
        u=[random.randint(-99,99) for _ in range(4)]
        a=D(X,w,u)
        ds=[a-D(X[:v]+X[v+1:],w[:v]+w[v+1:],u) for v in range(V)]
        lo=min(lo,min(ds));n+=V
        if r==0: print(V,'alternating map D',a,(V-3)/2,ds)
print(n,'differences, min',lo)
