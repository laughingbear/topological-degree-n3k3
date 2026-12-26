# B562: exact check of Addendum 52, Theorem 1 construction, whole numbers / fractions only
import itertools,random,sys
from fractions import Fraction as Fr
def det(M):
    M=[list(r) for r in M]; n=len(M); s=1; d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: M[i],M[p]=M[p],M[i]; s=-s
        d*=M[i][i]
        for r in range(i+1,n):
            f=Fr(M[r][i])/M[i][i]
            if f:
                for c in range(i,n): M[r][c]-=f*M[i][c]
    return d*s
def par(p):
    s=1; p=list(p)
    for i in range(len(p)):
        for j in range(i): 
            if p[j]>p[i]: s=-s
    return s
def build(m,M,up):
    q=4*(M+m)
    X={}
    for j in range(1,m+1):
        X['B',j]=(1,-(M+j),0,q**(2*j-1)); X['C',j]=(1,M+j,q**(2*j),0)
    X['o',0]=(-1,0,-q*q,-q)
    def st(j,k):
        e=j-k
        if e%3!=2: return 3*(e//3)
        return e+1 if (j==1 or (j,k) in up) else e-2
    S={}
    for j in range(1,m):
        for k in range(1,m): S.setdefault(st(j,k),[]).append((j,k))
    for i in S: X['A',i]=(0,0,1,Fr(q)**(2*i))
    # canonical simplices with coefficient
    def add(c,t,a):
        o=sorted(t); s=par(t); k=tuple(o); c[k]=c.get(k,0)+a*s
        if c[k]==0: del c[k]
    def bd(c):
        r={}
        for t,a in c.items():
            for i in range(len(t)): add(r,t[:i]+t[i+1:],a*(-1)**i)
        return r
    cone=lambda v,c:{k:a for k,a in _cone(v,c).items()}
    def _cone(v,c):
        r={}
        for t,a in c.items(): add(r,(v,)+t,a)
        return r
    def d4(t): return det([X[c] for c in t])
    T={}
    for i,cells in S.items():
        c={}
        for j,k in cells: 
            t=(('B',j),('B',j+1),('C',k),('C',k+1)); assert d4(t)>0; add(c,t,1)
        for t,a in bd(c).items():
            # far: A_i on the side of the cell; border positive orientation: det(cell corner, t)>0
            if a*d4((('A',i),)+t)>0: add(T,(('A',i),)+t,a)
    G=bd(T); K=dict(T)
    for t,a in G.items(): add(K,(('o',0),)+t,-a)
    assert not bd(K)
    for t,a in K.items(): assert abs(a)==1 and a*d4(t)>0
    # cover number at random vectors
    for _ in range(4):
        v=[Fr(random.randint(-10**6,10**6),random.randint(1,10**6)) for _ in range(4)]
        # scale coords so that directions are spread
        v=[v[0],v[1],v[2]*q**random.randint(0,2*m),v[3]*q**random.randint(0,2*m)]
        n=0
        for t in K:
            D=d4(t); ok=True
            for i in range(4):
                N=[X[c] for c in t]; N[i]=v
                x=det(N)/D
                assert x!=0
                if x<0: ok=False;break
            n+=ok
        assert n==1,(n)
    used=set(c for t in K for c in t)
    return K,T,G,used
def edges(K): return frozenset(e for t in K for e in itertools.combinations(t,2))
for m in (5,6,7):
    fr=[(j,k) for j in range(2,m-1) for k in range(2,m-1) if (j-k)%3==2]
    seen={}; Gs=set(); U=set(); cT=set(); nT=set()
    subs=[s for r in range(len(fr)+1) for s in itertools.combinations(fr,r)]
    if m==7: random.seed(1); subs=random.sample(subs,8)
    for up in subs:
        K,T,G,u=build(m,1,set(up)); seen[edges(K)]=up; Gs.add(frozenset(G.items())); U.add(frozenset(u))
        cT.add(len(set(c for t in T for c in t))); nT.add(len(T))
    print('m',m,'free',len(fr),'choices',len(subs),'different edge sets',len(seen),'G same',len(Gs)==1,'corners same',len(U)==1,'corners of T',cT,'tets of T',nT,flush=True)
for m in (8,10,12,16):
    print(m,'free',len([(j,k) for j in range(2,m-1) for k in range(2,m-1) if (j-k)%3==2]))
