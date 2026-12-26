# Lemma 1: both sides decided separately in exact arithmetic (z3), plus both cyclic orders, plus the variant "non-shared corner" dropped/strict
import random,itertools,sys,time
from z3 import *
from collections import Counter
from r_sph import sphere,det
def heights(T,X):
    s=Solver();y=[[Real(f'y{i}{c}') for c in range(4)] for i in range(3)]
    ev=lambda i,p:Sum([y[i][c]*X[p][c] for c in range(4)])
    for i in range(3):
        for j in range(3):
            if i!=j:
                for p in T[i]:
                    if p in T[j]: s.add(ev(i,p)==ev(j,p))
                    else: s.add(ev(i,p)>ev(j,p))
    return s.check()==sat
def circle(T,X,order=(0,1,2)):
    a,b,c=order;s=Solver();v=[Real(f'v{t}') for t in range(4)];non=[]
    for n,(i,j) in enumerate([(a,b),(b,c),(c,a)]):
        x={p:Real(f'x{n}_{t}') for t,p in enumerate(T[i])};z={p:Real(f'z{n}_{t}') for t,p in enumerate(T[j])}
        for w in list(x.values())+list(z.values()): s.add(w>=0)
        for t in range(4): s.add(v[t]==Sum([x[p]*X[p][t] for p in x])-Sum([z[p]*X[p][t] for p in z]))
        non+=[x[p] for p in x if p not in T[j]]+[z[p] for p in z if p not in T[i]]
    s.add(Sum(non)==1)
    return s.check()==sat
def ind(t,X): return any(det([X[p] for p in t]+[e])!=0 for e in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)])
def test(T,X):
    h=heights(T,X);c=circle(T,X);d=circle(T,X,(1,0,2))
    assert h==(not c)==(not d),(T,h,c,d)
    return h
random.seed(5);t0=time.time()
# A: small whole numbers (many touching/crossing/degenerate), rays in R^4 of any kind, shared corners frequent
for name,n,lo,hi,aff in [('rays R4 small',5,-1,1,0),('rays R4',6,-2,2,0),('points 3-space small',6,0,2,1),('points 3-space',7,-9,9,1),('points 9',9,-30,30,1)]:
    cnt=Counter()
    for _ in range(250):
        X={}
        while len(X)<n:
            p=tuple(random.randint(lo,hi) for _ in range(3))+((1,) if aff else (random.randint(lo,hi),))
            # distinct rays
            if any(p) and all(any(p[a]*r[b]!=p[b]*r[a] for a in range(4) for b in range(4)) or sum(x*y for x,y in zip(p,r))<0 for r in X.values()): X[len(X)]=p
        tr=[t for t in itertools.combinations(range(n),3) if ind(t,X)]
        if len(tr)<3: continue
        T=random.sample(tr,3);sh=sum(len(set(a)&set(b)) for a,b in itertools.combinations(T,2))
        cnt['heights' if test(T,X) else 'circle',min(sh,2)]+=1
    print(name,dict(cnt),round(time.time()-t0,1),flush=True)
cnt=Counter()
for m in (4,5,6,7):
    q,X,K=sphere(m,1)
    mem=[(('A',j-k),('B',j),('C',k)) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%2==0 and not(m%2 and (j,k)==(m,1))]
    faces={frozenset(f) for t in K for f in itertools.combinations(t,3)}
    assert all(frozenset(t) in faces for t in mem) and len(mem)==m*m//2
    al=list(itertools.combinations(mem,3))
    for T in random.sample(al,min(60,len(al))): cnt[m,'heights' if test(T,X) else 'circle']+=1
    # any three triangles of the sphere, not only members
    fl=[tuple(sorted(f)) for f in faces]
    for _ in range(40): cnt[m,'any faces: '+('heights' if test(random.sample(fl,3),X) else 'circle')]+=1
    print(m,round(time.time()-t0,1),flush=True)
print(dict(cnt))
