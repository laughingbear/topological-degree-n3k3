# test of Theorem 3, whole numbers: K = boundary of cyclic shape C(n,4), vectors in R^4 or R^5; "all generic splits have Euler number 1" against "every direction covered once" / "convex"
import random, itertools, numpy as np
from collections import defaultdict
def faces(F):
    S=[set(),set(),set(),set(F)]
    for f in F:
        for d in (1,2,3):
            for g in itertools.combinations(f,d): S[d-1].add(frozenset(g))
    return S
def orient(F):
    F=[tuple(sorted(f)) for f in F]; tri=defaultdict(list)
    for f in F:
        for i in range(4): tri[f[:i]+f[i+1:]].append((f,(-1)**i))
    o={F[0]:1}; q=[F[0]]
    while q:
        f=q.pop()
        for i in range(4):
            for g,s in tri[f[:i]+f[i+1:]]:
                if g!=f:
                    want=-o[f]*(-1)**i*s
                    if g in o: assert o[g]==want
                    else: o[g]=want; q.append(g)
    assert len(o)==len(F); return o
rnd=random.Random(3)
def cyc(n):
    return [f for f in itertools.combinations(range(n),4) if all(sum(1 for x in f if i<x<j)%2==0 for i in range(n) for j in range(i+1,n) if i not in f and j not in f)]
def det(M):
    M=[list(r) for r in M]; n=len(M)
    if n==1: return M[0][0]
    return sum((-1)**i*M[0][i]*det([r[:i]+r[i+1:] for r in M[1:]]) for i in range(n) if M[0][i])
def normal(rows):
    d=len(rows)+1
    return [(-1)**i*det([list(r[:i])+list(r[i+1:]) for r in rows]) for i in range(d)]
def test(K,P,d):
    n=len(P); S=[set(map(frozenset,x)) for x in faces([frozenset(f) for f in K])]; A=[(f,(-1)**k) for k in range(4) for f in S[k]]
    chi=lambda W:sum(s for f,s in A if f<=W)
    allgood=True
    for R in itertools.combinations(range(n),d-1):
        w=normal([P[i] for i in R]); s=[sum(a*b for a,b in zip(w,P[i])) for i in range(n)]
        pos={i for i in range(n) if s[i]>0}; neg={i for i in range(n) if s[i]<0}
        if len(pos)+len(neg)!=n-d+1: return None
        for k in range(d):
            for X in itertools.combinations(R,k):
                W=frozenset(pos|set(X)); 
                for U in (W,frozenset(neg|set(X))):
                    if 0<len(U)<n and chi(U)!=1: allgood=False;break
            if not allgood:break
        if not allgood:break
    if d==4:
        cover=set()
        for _ in range(60):
            z=[rnd.randint(-1000,1000) for _ in range(4)]; c=0
            for f in K:
                M=[P[i] for i in f]; D=det(M)
                if all(det(M[:i]+[z]+M[i+1:])*D>0 for i in range(4)): c+=1
            cover.add(c)
        o=orient([tuple(sorted(f)) for f in K]); sg={(1 if det([P[i] for i in sorted(f)])>0 else -1)*o[tuple(sorted(f))] for f in K}
        pointed=any(all(x>0 for x in s) for R in itertools.combinations(range(n),3) for s in [[x for i,x in enumerate(sum(a*b for a,b in zip(normal([P[j] for j in R]),P[i])) for i in range(n)) if i not in R]]) or any(all(x<0 for x in s) for R in itertools.combinations(range(n),3) for s in [[x for i,x in enumerate(sum(a*b for a,b in zip(normal([P[j] for j in R]),P[i])) for i in range(n)) if i not in R]])
        ok=('all tetrahedra turned alike',len(sg)==1,'cover numbers',tuple(sorted(cover)),'in a half-space',pointed)
    else:
        ok=True
        for f in K:
            w=normal([P[i] for i in f]); s=[sum(a*b for a,b in zip(w,P[i])) for i in range(n) if i not in f]
            if not(all(x>0 for x in s) or all(x<0 for x in s)): ok=False
    return allgood,ok
from collections import Counter
for d in (4,5):
    C=Counter()
    for T in range(700):
        n=rnd.choice((6,7)); K=cyc(n)
        if d==5: P=[[1]+[ (i-3)**k*30**(4-k)//1 for k in range(1,5)] for i in range(n)]; amp=[0,20000,4000,300,40]
        else:
            t=[i-3 for i in range(n)]; P=[[ (x**k)*20 for k in range(1,5)] for x in t]; cen=[sum(p[k] for p in P)//n for k in range(4)]; P=[[p[k]-cen[k] for k in range(4)] for p in P]; amp=[60,160,500,1400]
        g=rnd.choice((0.02,.1,.3,1)); P=[[x+int(rnd.uniform(-1,1)*g*a) for x,a in zip(p,amp)] for p in P]
        r=test(K,P,d); C[r]+=1
    print('d',d,'(all splits Euler number 1, covered once / convex):',dict(C))
