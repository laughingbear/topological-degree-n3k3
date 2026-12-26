import random, itertools as it
from fractions import Fraction as Fr
from f2 import *
random.seed(448)
def det(M):
    M=[[Fr(x) for x in r] for r in M];n=len(M);d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None:return 0
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f:
                for c in range(i,n):M[r][c]-=f*M[i][c]
    return d
def solve4(A,b): # A list of 4 column vectors
    D=det(A); return [det([b if j==i else A[j] for j in range(4)])/D for i in range(4)]
def cones_cross(P,T,U):
    """exact and independent of signs rules: plane of the two spans, six functionals on it"""
    T=list(T);U=list(U);S=set(T)&set(U)
    # kernel of [T | -U] (4x6), dimension 2
    cols=[P[i] for i in T]+[[-x for x in P[i]] for i in U]
    M=[[Fr(c[r]) for c in cols] for r in range(4)];piv=[];r=0
    for c in range(6):
        p=next((k for k in range(r,4) if M[k][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r];q=M[r][c];M[r]=[x/q for x in M[r]]
        for k in range(4):
            if k!=r and M[k][c]!=0:
                q=M[k][c];M[k]=[x-q*y for x,y in zip(M[k],M[r])]
        piv.append(c);r+=1
        if r==4:break
    fr=[c for c in range(6) if c not in piv];B=[]
    for f in fr:
        v=[Fr(0)]*6;v[f]=Fr(1)
        for k,c in enumerate(piv):v[c]=-M[k][f]
        B.append(v)
    assert len(B)==2
    for i in range(6):
        g=(B[0][i],B[1][i])
        if g==(0,0):continue
        for s in(1,-1):
            d=(-s*g[1],s*g[0]);x=[d[0]*B[0][k]+d[1]*B[1][k] for k in range(6)]
            if min(x)>=0:
                if S:
                    a=next(iter(S));ia=T.index(a);ib=3+U.index(a)
                    if all(x[k]==0 for k in range(6) if k not in(ia,ib)):continue
                return True
    return False
G=gp()
bad=0;tot=0;cr=0;tr=0
for trial in range(60):
    mode=trial%3
    if mode==0: P=[[random.randint(-50,50) for _ in range(3)]+[1] for _ in range(12)]
    elif mode==1: P=[[random.randint(-50,50) for _ in range(4)] for _ in range(12)]
    else: # spread thin triangles, few crossings
        P=[[random.randint(-9,9)+60*random.randint(-3,3) for _ in range(3)]+[1] for _ in range(12)]
    sg={};z=False
    for q,v in var.items():
        d=det([P[i] for i in q]); 
        if d==0:z=True;break
        sg[v]=d>0
    if z:continue
    tr+=1
    h=lambda l:sg[abs(l)]==(l>0)
    assert all(any(h(l) for l in c) for c in G)
    for T,U in it.combinations(members,2):
        viol=any(not any(h(l) for l in c) for c in nocross([T,U]));x=cones_cross(P,T,U);tot+=1;cr+=x;bad+=(viol!=x)
    # windows straight from words: signs of dets with rows taken in the stated order
    for w in W:
        for q in it.combinations(range(6),4):
            assert (det([P[w[i]] for i in q])>0)==h(lit(*[w[i] for i in q]))
print('real tables',tr,'pairs',tot,'crossing',cr,'disagreement with F rules',bad)
# windows from words over S in Z_2^m, and general p: names
def word_table(p,m,n2,rng):
    S=[(0,0),(0,1),(1,0),(1,1)]
    while True:
        w=[rng.choice(S+['1','2']) for _ in range(m)]
        if '1' in w and '2' in w:break
    def put(l1,l2):
        W_=[l1 if c=='1' else l2 if c=='2' else c for c in w]; return W_
    def row(W_):return tuple(c[0]%p for c in W_)
    def col(W_):return tuple(c[1]%p for c in W_)
    lab=lambda r,c:tuple((a-b)%p for a,b in zip(r,c)) # col = y', c'_(y')=c_(-y')
    return S,put,row,col,lab
rng=random.Random(1)
for p in(2,3,5,7,11):
    for _ in range(200):
        m=rng.randint(2,9);S,put,row,col,lab=word_table(p,m,0,rng)
        R={(u):row(put((u[0],0),(u[1],0))) for u in S};K={v:col(put((0,v[0]),(0,v[1]))) for v in S}
        L={}
        for u in S:
            for v in S:
                e=((u[0]-v[0]),(u[1]-v[1])); e=tuple(t%2 for t in e) if p==2 else e
                L.setdefault(e,set()).add(lab(R[u],K[v]))
        assert len(set(R.values()))==4==len(set(K.values())) and all(len(x)==1 for x in L.values())
        assert len(L)==(4 if p==2 else 9)==len(set(map(lambda x:next(iter(x)),L.values())))
        for s in S: # window (L,s),(s,L)
            for o in(0,1):
                g=(lambda l:put(l,s)) if o==0 else (lambda l:put(s,l))
                f=(lambda e,z:(e,z)) if o==0 else (lambda e,z:(z,e))
                for l in S:
                    a,b,c=lab(row(g(l)),col(g(l))),row(g(l)),col(g(l))
                    z=s[0]-s[1];e=l[0]-l[1]
                    k=f(e,z); k=tuple(t%2 for t in k) if p==2 else k
                    assert L[k]=={a} and R[f(l[0],s[0])]==b and K[f(l[1],s[1])]==c
print('names of windows: ok for p=2,3,5,7,11')
# classes for 17 points
P17=[('a',(i,j)) for i in(-1,0,1) for j in(-1,0,1)]+[(g,w) for g in'bc' for w in V];I={q:i for i,q in enumerate(P17)}
par={}
def find(x):
    while par.get(x,x)!=x:x=par[x]
    return x
def sl(q):
    s=1
    for i in range(4):
        for j in range(i+1,4):
            if q[i]>q[j]:s=-s
    return s,tuple(sorted(q))
WW=[]
for o in(0,1):
    f=(lambda e,z:(e,z)) if o==0 else (lambda e,z:(z,e))
    for x,y in V:
        z=x-y;WW.append([I['a',f(e,z)] for e in(-1,0,1)]+[I['b',f(e,x)] for e in(0,1)]+[I['c',f(e,y)] for e in(0,1)])
for w in WW[1:]:
    for q in it.combinations(range(7),4):
        A=sl([WW[0][i] for i in q]);B=sl([w[i] for i in q])
        for g in(1,-1):
            r,t=find((g*A[0],A[1])),find((g*B[0],B[1]))
            if r!=t:par[r]=t
allv=[(g,q) for g in(1,-1) for q in it.combinations(range(17),4)]
print('17 points: classes',len({find(v) for v in allv})//2)
# GP and cosets in S3, and Long's coset products
Gs=list(it.permutations(range(3)));mul=lambda a,b:tuple(a[b[i]] for i in range(3));inv=lambda a:tuple(sorted(range(3),key=lambda i:a[i]))
def table(Gs,mul):return [(('a',mul(x,y)),('b',x),('c',y)) for x in Gs for y in Gs]
def gpnames(Gs,mul):
    T=table(Gs,mul);n=0
    pts=sorted({p for t in T for p in t})
    for p,q in it.combinations(pts,2):
        # two different members with a second common corner, one through p, one through q; or one member with both
        ok=any(p in t and q in t for t in T) or any(t!=u and p in t and q in u and set(t)&set(u) for t in T for u in T)
        assert ok,(p,q);n+=1
    return n
print('GP pairs S3',gpnames(Gs,mul),'Z2',gpnames([0,1],lambda a,b:(a+b)%2),'Z3',gpnames([0,1,2],lambda a,b:(a+b)%3))
for gen in Gs:
    H=[(0,1,2)];
    while mul(H[-1],gen)!=(0,1,2):H.append(mul(H[-1],gen))
    for r in Gs:
        for s in Gs:
            for i in range(len(H)):
                for j in range(len(H)):
                    assert mul(mul(r,H[i]),mul(H[j],s))==mul(mul(r,H[(i+j)%len(H)]),s)
print('left x right cosets ok')
# Progressions in Z_T: table of a+id,b+jd is [k] in Z_K, K=ord d, iff the terms are different
from math import gcd
n=0
for T in(4,8,9,16,25,27):
    for d in range(T):
        K=T//gcd(T,d) if d else 1
        for k in range(1,T+1):
            diff=len({i*d%T for i in range(k)})==k
            assert diff==(K>=k)
            if diff: assert all((((i+j-u-v)*d)%T==0)==((i+j-u-v)%K==0) for i in range(k) for j in range(k) for u in range(k) for v in range(k)) if k<=6 else True; n+=1
print('Z_T progressions ok',n)
