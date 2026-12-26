# own check of P822, whole numbers only. usage: rk.py
import itertools, random, sys
from fractions import Fraction
from collections import Counter, defaultdict
def det(r):
    a=[list(x) for x in r]; n=len(a); s=1; pr=1
    for i in range(n-1):   # Bareiss
        if a[i][i]==0:
            for k in range(i+1,n):
                if a[k][i]: a[i],a[k]=a[k],a[i]; s=-s; break
            else: return 0
        for j in range(i+1,n):
            for k in range(i+1,n): a[j][k]=(a[j][k]*a[i][i]-a[j][i]*a[i][k])//pr
        pr=a[i][i]
    return s*a[-1][-1]
sg=lambda x:(x>0)-(x<0)
def points(m,M):
    q=4*(M+m); L={}
    for j in range(1,m+1):
        L['B',j]=(1,-(M+j),0,q**(2*j-1)); L['C',j]=(1,M+j,q**(2*j),0)
    for i in range(-2*m,2*m+1):
        L['A',i]=(0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)
    L['o',0]=(-1,0,-q*q,-q); return L
def stripe(m,rule,j,k,ch):
    e=j-k
    if rule==2: return 2*(e//2)
    if e%3!=2: return 3*(e//3)
    if j==1: return e+1
    if 2<=j<=m-2 and 2<=k<=m-2: return e+1 if ch[j,k] else e-2
    return e-2
def norm(t):   # sorted tuple, sign
    s=1;t=list(t)
    for i in range(len(t)):
        for j in range(len(t)-1-i):
            if t[j]>t[j+1]: t[j],t[j+1]=t[j+1],t[j]; s=-s
    return tuple(t),s
def bd(ch):
    R=Counter()
    for t,c in ch.items():
        for i in range(len(t)): R[t[:i]+t[i+1:]]+=c*(-1)**i
    return {t:c for t,c in R.items() if c}
def build(m,M,rule,ch=None):
    L=points(m,M); S=defaultdict(dict)
    for j in range(1,m):
        for k in range(1,m):
            t,s=norm([('B',j),('B',j+1),('C',k),('C',k+1)])
            S[stripe(m,rule,j,k,ch)][t]=sg(det([L[v] for v in t]))
    K=Counter()
    for i,cells in S.items():
        for t,c in bd(cells).items():
            if c*det([L['A',i]]+[L[v] for v in t])>0:
                u,s=norm((('A',i),)+t); K[u]+=s*c
    G=bd(K)
    for t,c in G.items():
        u,s=norm((('o',0),)+t); K[u]-=s*c
    return L,S,{t:c for t,c in K.items() if c},G
def check(m,M,rule,ch=None,pairs=False,rays=20):
    L,S,K,G=build(m,M,rule,ch)
    assert not bd(K)
    for t,c in K.items():
        assert abs(c)==1 and c*det([L[v] for v in t])>0,(m,M,t)
    # each triangle in exactly 2 tets, opposite sides follows from bd=0 & signs
    tri=Counter(f for t in K for f in itertools.combinations(t,3)); assert set(tri.values())=={2}
    V={v for t in K for v in t}; E={f for t in K for f in itertools.combinations(t,2)}
    # vertex links: chi 2, connected; edge links one circle
    for v in V:
        lk=[tuple(x for x in t if x!=v) for t in K if v in t]
        le={f for t in lk for f in itertools.combinations(t,2)}; lv={x for t in lk for x in t}
        assert len(lv)-len(le)+len(lk)==2
        for x in lv:
            nb=defaultdict(list)
            for t in lk:
                if x in t: a,b=[y for y in t if y!=x]; nb[a].append(b); nb[b].append(a)
            st=next(iter(nb)); seen={st}; q=[st]
            while q:
                for y in nb[q.pop()]:
                    if y not in seen: seen.add(y); q.append(y)
            assert len(seen)==len(nb) and all(len(z)==2 for z in nb.values())
        st=lk[0][0]; seen={st};q=[st]; adj=defaultdict(set)
        for a,b in le: adj[a].add(b);adj[b].add(a)
        while q:
            for y in adj[q.pop()]:
                if y not in seen: seen.add(y);q.append(y)
        assert seen==lv
    # covering number at random directions (many scales)
    T=list(K); vl=list(V)
    for _ in range(rays):
        w=[0]*4
        for v in random.sample(vl,random.choice([2,3,4,5])):
            c=random.choice([1,-1,1,1])*random.randint(1,10**random.randint(1,12))
            w=[x*1 + c*y for x,y in zip(w,L[v])]
        w=[10**6*x+random.randint(-999,999) for x in w]
        n=0; bad=False
        for t in T:
            P=[L[v] for v in t]; d=sg(det(P)); s=[sg(det(P[:i]+[w]+P[i+1:]))*d for i in range(4)]
            if min(s)==0 and min(s)>=0: bad=True
            n+= min(s)>0
        if not bad: assert n==1,(m,n)
    if pairs:
        for a,b in itertools.combinations(T,2): assert sep(L,a,b),(a,b)
    return L,S,K,V,E,tri
def rank_kernel(vs):  # vs vectors: kernel of combination, returns list basis
    n=len(vs); A=[[Fraction(vs[c][r]) for c in range(n)] for r in range(4)]
    piv=[];r=0
    for c in range(n):
        p=next((x for x in range(r,4) if A[x][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; iv=A[r][c]; A[r]=[x/iv for x in A[r]]
        for x in range(4):
            if x!=r and A[x][c]: f=A[x][c]; A[x]=[y-f*z for y,z in zip(A[x],A[r])]
        piv.append(c); r+=1
        if r==4: break
    B=[]
    for f in range(n):
        if f in piv: continue
        k=[Fraction(0)]*n;k[f]=Fraction(1)
        for i,c in enumerate(piv): k[c]=-A[i][f]
        B.append(k)
    return B
def sep(L,a,b):
    # cones meet exactly in common face iff no dependence with + on a\b and b\a negated, free on common, nonzero outside common
    cm=[v for v in a if v in b]; xs=[L[v] for v in a if v not in b]+[tuple(-y for y in L[v]) for v in b if v not in a]
    cc=[L[v] for v in cm]; n=len(xs)
    for r in range(1,n+1):
        for sub in itertools.combinations(xs,r):
            B=rank_kernel(list(sub)+cc)
            if len(B)==1:
                k=B[0][:r]
                if all(x>0 for x in k) or all(x<0 for x in k): return False
    return True
