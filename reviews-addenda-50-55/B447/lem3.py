# exact: H by moment-curve rule; Lemma 3 construction written from the text; unions with t copies
from fractions import Fraction as Fr
import itertools as I
def solve(A,b):
    n=len(A);M=[list(map(Fr,r))+[Fr(x)] for r,x in zip(A,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0);M[c],M[p]=M[p],M[c]
        M[c]=[x/M[c][c] for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:M[i]=[x-M[i][c]*y for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def det3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def normal(P):
    return [(-1)**k*det3(*[[p[j] for j in range(4) if j!=k] for p in P]) for k in range(4)]
def mul(*fs):
    r=[Fr(1)]
    for f in fs:
        n=[Fr(0)]*(len(r)+1)
        for i,x in enumerate(r): n[i]-=x*f;n[i+1]+=x
        r=n
    return r
order=dict(p1=0,x=1,p2=2,y=3,p3=4,q=5)
mom=lambda s:[Fr(1),Fr(s),Fr(s)**2,Fr(s)**3]
def fun(a,b,c,d): return [-x for x in mul(a,b,c,d)[:4]]  # s^4-(s-a)..(s-d)
def makeH(d):
    X={k:mom(s) for k,s in order.items()};h={k:Fr(s)**4 for k,s in order.items()}
    y={}
    y['p1','p2','x']=fun(0,1,2,2); y['p2','p3','y']=fun(3,4,2,2)
    off=[Fr(0),Fr(1),Fr(2),Fr(-1)]
    for z,(a,b) in dict(z=('p1','p3'),s=('q','x'),r=('q','y')).items():
        f=fun(order[a],order[a],order[b],order[b])
        X[z]=[(u+v)/2+d*o for u,v,o in zip(X[a],X[b],off)];h[z]=dot(f,X[z]);y[(a,b,z)]=f
    return X,h,y
def check(X,h,y):
    m=None
    for T,f in y.items():
        assert any(normal([X[p] for p in T]))
        for p in X:
            g=h[p]-dot(f,X[p])
            if p in T: assert g==0
            else:
                if g<=0:return None
                m=g if m is None or g<m else m
    return m
X,h,y=makeH(Fr(1,1000));print('H gap',check(X,h,y) is not None)
# general position: random small move
import random
random.seed(5)
for p in X:
    X[p]=[c+Fr(random.randint(-99,99),10**6) for c in X[p]];h[p]+=Fr(random.randint(-99,99),10**6)
def keep(X,h,y):
    ny={}
    for T,f in y.items():
        P=[X[p] for p in T];n=normal(P);ny[T]=solve(P+[n],[h[p] for p in T]+[dot(f,n)])
    return ny
y=keep(X,h,y);print('moved H ok',check(X,h,y) is not None)
R={'z','s','r'}
N={T:normal([X[p] for p in T]) for T in y}
V={}
for u in X:
    if u in R: continue
    A,B=[T for T in y if u in T]
    # solve (yA-yB)v=0,(nA-nB)v=0,nA v=1, fourth: v orthogonal to u
    V[u]=solve([[a-b for a,b in zip(y[A],y[B])],[a-b for a,b in zip(N[A],N[B])],N[A],X[u]],[0,0,1,0])
    assert dot(y[A],V[u])==dot(y[B],V[u]) and dot(N[A],V[u])==dot(N[B],V[u])==1
def union(t,e):
    XX={r:X[r] for r in R};hh={r:h[r] for r in R};yy={}
    for i in range(t):
        for u in V:
            T=next(T for T in y if u in T)
            XX[u,i]=[a+e*i*b for a,b in zip(X[u],V[u])];hh[u,i]=h[u]+e*i*dot(y[T],V[u])+e*e*i*i
        for T in y:
            n=N[T];z=[c/dot(n,n) for c in n]
            C=[p if p in R else (p,i) for p in T]
            yy[tuple(C)]=solve([XX[c] for c in C]+[z],[hh[c] for c in C]+[dot(y[T],z)+2*e*i])
    return XX,hh,yy
for t in (2,3,6):
    e=Fr(1,1000)
    while True:
        U=union(t,e);c=check(*U)
        if c is not None: print('t',t,'points',len(U[0]),'members',len(U[2]),'eps 10^-%d'%len(str(e.denominator)),'OK');break
        e/=1000
        if e<Fr(1,10**60): print('t',t,'fails');break
