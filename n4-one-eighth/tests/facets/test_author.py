# checks on real 4-polytopes with whole coordinates (exact): pulling order, triangle tau_Q in P', counts, inequality steps
import itertools,random,sys
from fractions import Fraction as Fr
import numpy as np
def det(M):
    M=[list(map(Fr,r)) for r in M];n=len(M);d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None:return Fr(0)
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f:
                for c in range(i,n):M[r][c]-=f*M[i][c]
    return d
def hyper(P4):
    M=[list(p)+[1] for p in P4]; v=[]
    for j in range(5):
        v.append((-1)**j*int(det([[r[c] for c in range(5) if c!=j] for r in M])))
    return v
def facets(X):
    A=np.array([list(p)+[1] for p in X],dtype=object);F=set()
    seen=set()
    for S in itertools.combinations(range(len(X)),4):
        if any(set(S)<=f for f in F):continue
        h=hyper([X[i] for i in S])
        if not any(h):continue
        s=A.dot(np.array(h,dtype=object))
        if (s>=0).all() or (s<=0).all():F.add(frozenset(np.nonzero(s==0)[0].tolist()))
    return F
def verts(X):
    # keep hull vertices: points lying in >=4 facets with intersection = itself
    F=facets(X);out=[]
    for i in range(len(X)):
        fs=[f for f in F if i in f]
        if fs and frozenset.intersection(*fs)==frozenset([i]):out.append(i)
    return [X[i] for i in out]
def faces2(F):
    F=list(F);R=set()
    for a,b in itertools.combinations(F,2):
        c=a&b
        if len(c)>=3:R.add(c)
    return R
def edgesof(R):
    E=set();R=list(R)
    for a,b in itertools.combinations(R,2):
        c=a&b
        if len(c)==2:E.add(c)
    return E
def pull_all(F,R,E,order):
    # full pulling: recursive, first vertex in order in each face
    pos={v:i for i,v in enumerate(order)}
    def tri(face,dim):
        if len(face)==dim+1:return [face]
        v=min(face,key=pos.get)
        sub=[g for g in ({3:R,2:E}[dim]) if g<face and v not in g]
        return [s|{v} for g in sub for s in tri(g,dim-1)]
    T=[]
    for f in F:T+=tri(f,3)
    return T
def run(X,name,rng):
    X=verts(X);n=len(X);F=facets(X);R=faces2(F);E=edgesof(R)
    assert n-len(E)+len(R)-len(F)==0
    N=[f for f in F if len(f)>4]
    order=list(range(n));rng.shuffle(order);T=pull_all(F,R,E,order)
    assert len(set(T))==len(T) and all(len(t)==4 for t in T)
    cnt={}
    for t in T:
        for s in itertools.combinations(sorted(t),3):cnt[s]=cnt.get(s,0)+1
    assert set(cnt.values())=={2}
    ed={s for t in T for s in itertools.combinations(sorted(t),2)}
    assert n-len(ed)+len(cnt)-len(T)==0 and len({v for t in T for v in t})==n
    assert sum(len(q)-3 for q in F)<=len(T)<=n*(n-3)//2
    inc=sum(1 for q in F for e in E if e<q);assert inc<=6*len(T)
    # tau: for random H, choose triangle, then test it is a face when v first
    tested=0
    for D in (3,4,5,7):
        H={e for e in E if sum(e<q for q in F)>=D}
        for q in N:
            good=[(v,e) for e in E if e<q for v in q-e if sum(frozenset(p) in H for p in itertools.combinations(sorted(e|{v}),2))!=1]
            assert good
            v,e=rng.choice(good);o=[v]+[u for u in rng.sample(range(n),n) if u!=v]
            # v first among Q but not globally: put outsiders before
            out=[u for u in o if u not in q];o=out[:len(out)//2]+[v]+[u for u in o if u in q and u!=v]+out[len(out)//2:]
            T2=pull_all(F,R,E,o);assert any(e|{v}<=t for t in T2);tested+=1
            for p in itertools.combinations(sorted(e|{v}),2):
                p=frozenset(p);c=sum(p<=g for g in F);assert (p in E) or c<=2
            assert sum((e|{v})<=g for g in F)<=2
    print(name,'n',n,'facets',len(F),'nonsimplex',len(N),'sizes',sorted({len(f) for f in N}),'tau tests',tested,flush=True)
rng=random.Random(1)
c=[p for p in itertools.product((-1,0,1),repeat=4) if sum(map(abs,p))==2]
run(c,'24-cell',rng);run(list(itertools.product((0,1),repeat=4)),'cube',rng)
G=list(itertools.product(range(3),repeat=4))
for k in range(25):run(rng.sample(G,rng.randint(9,16)),'grid%d'%k,rng)
# combinatorial claim, all H, on sample 3-polytopes graphs is a hand proof
