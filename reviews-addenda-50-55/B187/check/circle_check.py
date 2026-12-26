# Review B187: own check of K (circle form). Exact combinatorics (whole numbers), angles in floats only at the very end.
# Points in R^4 with whole coordinates; the triangulation of the moving lifting is computed at exact rational directions in every arc between flips.
import itertools, math, random
from fractions import Fraction as F
random.seed(5); n=9
X=[tuple(random.randint(-30,30) for _ in range(4)) for _ in range(n)]
def det(M):
    M=[list(map(F,r)) for r in M]; d=F(1); k=len(M)
    for i in range(k):
        p=next((r for r in range(i,k) if M[r][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,k):
            q=M[r][i]/M[i][i]; M[r]=[a-q*b for a,b in zip(M[r],M[i])]
    return d
for five in itertools.combinations(X,5): assert det([(1,)+p for p in five])!=0
# facets with inner normal (functional smallest on the facet)
fac={}
for T in itertools.combinations(range(n),4):
    p=X[T[0]]; R=[[a-b for a,b in zip(X[i],p)] for i in T[1:]]
    N=[(-1)**k*det([[r[c] for c in range(4) if c!=k] for r in R]) for k in range(4)]
    v=[sum(a*(b-c) for a,b,c in zip(N,X[i],p)) for i in range(n) if i not in T]
    if all(x>0 for x in v): fac[T]=N
    elif all(x<0 for x in v): fac[T]=[-x for x in N]
tri={}
for T in fac:
    for t in itertools.combinations(T,3): tri.setdefault(t,[]).append(T)
assert all(len(v)==2 for v in tri.values())
ang=lambda N:math.atan2(N[3],N[2])
def life(t):
    a,b=(ang(fac[T]) for T in tri[t]); d=(b-a)%(2*math.pi); return (a,d) if d<math.pi else (b,2*math.pi-d)
def lower(c,s):      # lower triangles of the lifted plane set, lifting c*x3+s*x4, exact
    Y=[(x[0],x[1],c*x[2]+s*x[3]) for x in X]; out=set()
    for t in itertools.combinations(range(n),3):
        a,b,d=(Y[i] for i in t); o=(b[0]-a[0])*(d[1]-a[1])-(b[1]-a[1])*(d[0]-a[0]); assert o!=0
        ok=True
        for i in range(n):
            if i in t: continue
            M=[[p[k]-a[k] for k in range(3)] for p in (b,d,Y[i])]
            if det(M)*(1 if o>0 else -1)<=0: ok=False;break
        if ok: out.add(t)
    return out
cuts=sorted(ang(N)%(2*math.pi) for N in fac.values()); tot=0; seen=set(); kinds={}; prev=None; first=None; arcs=0
for a,b in zip(cuts,cuts[1:]+[cuts[0]+2*math.pi]):
    m=(a+b)/2; c,s=F(math.cos(m)).limit_denominator(10**7),F(math.sin(m)).limit_denominator(10**7)
    L=lower(c,s); tot+=len(L)*(b-a); seen|=L; assert len(L)<=2*n-5
    pred={t for t in tri if (m-life(t)[0])%(2*math.pi)<life(t)[1]}; assert pred==L; arcs+=1
    if prev is not None: k=(len(prev-L),len(L-prev)); kinds[k]=kinds.get(k,0)+1
    else: first=L
    prev=L
k=(len(prev-first),len(first-prev)); kinds[k]=kinds.get(k,0)+1
print('n',n,'tetrahedra',len(fac),'triangular faces',len(tri),'seen on the circle',len(seen),'same set',seen==set(tri))
print('longest lifetime %.4f < pi'%max(life(t)[1] for t in tri),'| sum of lifetimes %.9f'%sum(life(t)[1] for t in tri),'integral %.9f'%tot,'bound 2 pi(2n-5) = %.3f'%(2*math.pi*(2*n-5)))
print('changes (triangles lost, triangles gained): count',kinds,' arcs',arcs)
