import sys,math,random,itertools
from collections import defaultdict
def load(fn):
    S=[];
    for l in open(fn):
        if l.startswith('SHAPE'): S.append((l.strip(),[]))
        elif l.strip():
            v=tuple(map(int,l.split())); assert len(v)==5; S[-1][1].append(v)
    return S
def cross(a,b,c,d):  # generalized cross product of 4 vectors in Z^5
    # 2x2 minors of (a,b), and (c,d); Laplace
    P=[[a[i]*b[j]-a[j]*b[i] for j in range(5)] for i in range(5)]
    Q=[[c[i]*d[j]-c[j]*d[i] for j in range(5)] for i in range(5)]
    n=[]
    for m in range(5):
        p,q,r,s=[i for i in range(5) if i!=m]
        x=P[p][q]*Q[r][s]-P[p][r]*Q[q][s]+P[p][s]*Q[q][r]+P[q][r]*Q[p][s]-P[q][s]*Q[p][r]+P[r][s]*Q[p][q]
        n.append(-x if m&1 else x)
    return tuple(n)
def dot(n,v): return n[0]*v[0]+n[1]*v[1]+n[2]*v[2]+n[3]*v[3]+n[4]*v[4]
class Bad(Exception): pass
def hull(P,ids):
    """dict facet(sorted tuple)->inner normal. strict everywhere, else Bad"""
    ids=list(ids); A=ids[:5]
    c=[sum(P[i][t] for i in A) for t in range(5)]  # interior ray of start cone
    F={}
    def add(f):
        n=cross(*(P[i] for i in f)); s=dot(n,c)
        if s==0: raise Bad('degenerate')
        F[f]=n if s>0 else tuple(-x for x in n)
    for i in range(5): add(tuple(sorted(A[:i]+A[i+1:])))
    for v in ids[5:]:
        vis=[]
        for f,n in F.items():
            s=dot(n,P[v])
            if s==0: raise Bad('zero')
            if s<0: vis.append(f)
        if len(vis)==len(F): raise Bad('not pointed')
        cnt=defaultdict(int)
        for f in vis:
            del F[f]
            for r in itertools.combinations(f,3): cnt[r]+=1
        for r,k in cnt.items():
            if k==1: add(tuple(sorted(r+(v,))))
    return F
def certify(P,ids,F):
    """independent of the way F was built: normals recomputed, strictly positive on all
    other corners; every triangle in exactly 2 tetrahedra; dual graph connected"""
    ids=list(ids); tri=defaultdict(list)
    for f,n in F.items():
        assert n in (cross(*(P[i] for i in f)),tuple(-x for x in cross(*(P[i] for i in f))))
        for i in ids:
            s=dot(n,P[i]); assert (s==0) if i in f else (s>0)
        for r in itertools.combinations(f,3): tri[r].append(f)
    assert all(len(x)==2 for x in tri.values())
    seen={next(iter(F))}; st=list(seen)
    while st:
        f=st.pop()
        for r in itertools.combinations(f,3):
            for g in tri[r]:
                if g not in seen: seen.add(g); st.append(g)
    assert len(seen)==len(F)
    h=[sum(n[t] for n in F.values()) for t in range(5)]
    assert all(dot(h,P[i])>0 for i in ids)
    return tri
def degs(F):
    d=defaultdict(int)
    for f in F:
        for e in itertools.combinations(f,2): d[e]+=1
    return d
def beta(F): return sum(1 for x in degs(F).values() if x!=4)
def greedy(tri,d,T=200,seed=1):
    R=random.Random(seed); best=0; L=list(tri)
    for t in range(T):
        R.shuffle(L)
        if t%2: L.sort(key=lambda f:sum(1/d[e] for e in itertools.combinations(f,2)),reverse=bool(t%4==1))
        u=set();c=0
        for f in L:
            es=[(f[0],f[1]),(f[0],f[2]),(f[1],f[2])]
            if not any(e in u for e in es): u.update(es);c+=1
        best=max(best,c)
    return best
def analyse(P,full=True):
    V=len(P); F=hull(P,range(V)); tri=certify(P,range(V),F); d=degs(F)
    assert len({i for f in F for i in f})==V
    allE=len(d)==V*(V-1)//2; assert len(F)==V*(V-3)//2 or not allE
    b=beta(F); h=defaultdict(int)
    for x in d.values(): h[x]+=1
    T8=sum(all(d[e]<8 for e in itertools.combinations(r,2)) for r in tri)
    cost=[];br=0
    for v in range(V):
        G=hull(P,[i for i in range(V) if i!=v]); 
        dG=degs(G); assert not allE or len(dG)==(V-1)*(V-2)//2
        cost.append(b-beta(G))
        new=[f for f in G if f not in F]; assert not allE or len(new)==V-4
        rc=defaultdict(int)
        for f in new:
            for r in itertools.combinations(f,3): rc[r]+=1
        if any(sum(rc[r]==2 for r in itertools.combinations(f,3))>=3 for f in new): br+=1
    return dict(V=V,F=F,tri=tri,d=d,allE=allE,beta=b,hist=dict(sorted(h.items())),T8=T8,cost=cost,br=br,maxdeg=max(d.values()))
