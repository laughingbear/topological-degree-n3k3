# real shapes, exact integers. independent of price.py
import random,itertools
from itertools import combinations as C
def det(M):
    M=[list(r) for r in M];n=len(M);s=1;pr=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//pr
        pr=M[k][k]
    return s*M[-1][-1]
def psign(t):
    s=1
    for i in range(len(t)):
        for j in range(i):
            if t[j]>t[i]: s=-s
    return s
class Shape:
    def __init__(s,X,W):
        s.X=X;s.W=W;s.V=len(X);V=s.V
        s.g5={}
        for S in C(range(V),5):
            d=det([[1]+list(X[i]) for i in S]); 
            if d==0: raise ValueError
            s.g5[S]=1 if d>0 else -1
        s.c4={}
        for S in C(range(V),4):
            d=det([W[i] for i in S])
            if d==0: raise ValueError
            s.c4[S]=1 if d>0 else -1
        s.side={}
        s.surf=[]
        s.sides()
    def g(s,*t): return s.g5[tuple(sorted(t))]*psign(t)
    def chi(s,*t): return s.c4[tuple(sorted(t))]*psign(t)
    def sides(s):
        s.B={}
        for T in C(range(s.V),4):
            P=frozenset(x for x in range(s.V) if x not in T and s.g(*T,x)>0); N=frozenset(x for x in range(s.V) if x not in T and x not in P)
            s.B[T]=(P,N)
            if not P or not N: s.surf.append(T)
        s.surfset=set(s.surf)
        s.edges=set(frozenset(e) for T in s.surf for e in C(T,2))
        s.verts=set(x for T in s.surf for x in T)
    def lam(s,S,i): # sign of face opposite S[i]
        S=tuple(S);return (-1)**i*s.g(*S)*s.chi(*(S[:i]+S[i+1:]))
    def facesign(s,T): # surface tetra sign
        x=next(y for y in range(s.V) if y not in T); return s.lam((x,)+tuple(T),0)
    def degree(s,seed=1):
        R=random.Random(seed)
        while 1:
            u=[R.randint(-10**4,10**4) for _ in range(4)]
            A=[0]*5;ok=True
            for T in s.surf:
                D=det([s.W[i] for i in T]);neg=0
                for k in range(4):
                    m=[s.W[i] for i in T];m[k]=u;dd=det(m)
                    if dd==0: ok=False
                    neg+= (dd>0)!=(D>0)
                A[neg]+=s.facesign(T)
            if ok: return A
def pi(L):
    from fractions import Fraction as F
    return F(24,L*(L+1)*(L+2)*(L+3)*(L+4))
def grow(V,rng,neigh=True,W=None,tries=20000):
    """random shape by adding points; neigh: all edges present"""
    B=1000
    while 1:
        m=rng.choice(['sph','mom'])
        X=[]
        def pt():
            if m=='mom':
                t=rng.uniform(-1.2,1.2);nz=rng.choice([0,.01,.05,.1]);v=[t,t*t,t**3,t**4];v=[a+rng.gauss(0,nz) for a in v]
            else:
                import math
                t=rng.uniform(0,6.2831853);nz=rng.choice([0.02,.1,.2]);v=[math.cos(t),math.sin(t),math.cos(2*t),math.sin(2*t)];v=[a+rng.gauss(0,nz) for a in v]
            return tuple(int(round(a*10**4)) for a in v)
        fails=0
        while len(X)<V and fails<300:
            Y=X+[pt()]
            if len(Y)<6: X=Y;continue
            try: S=Shape(Y,[tuple(rng.randint(-99,99) for _ in range(4)) for _ in Y])
            except ValueError: fails+=1;continue
            if len(S.verts)==len(Y) and (not neigh or len(S.edges)==len(Y)*(len(Y)-1)//2): X=Y
            else: fails+=1
        if len(X)==V: return X
def ring(s,p,q):
    lk=[tuple(x for x in T if x not in(p,q)) for T in s.surf if p in T and q in T]
    if not lk: return None
    adj={}
    for a,b in lk: adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a)
    st=min(adj);r=[st];prev=None;cur=st
    while 1:
        nx=[y for y in adj[cur] if y!=prev][0] if prev is not None else adj[cur][0]
        if nx==st: break
        r.append(nx);prev,cur=cur,nx
    if s.g(p,q,r[0],r[1],r[2])<0: r=[r[0]]+r[:0:-1]
    return r
