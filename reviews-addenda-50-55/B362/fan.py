# own check, written from P822 sections 2-7 only; whole numbers
import itertools, sys, random
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
def setup(m,M=1):
    q=4*(M+m); V={}
    for j in range(1,m+1):
        V['B',j]=(1,-(M+j),0,q**(2*j-1)); V['C',j]=(1,M+j,q**(2*j),0)
    for i in range(-m-3,m+4):
        s=q**(2*max(0,-i)); V['A',i]=(0,0,s,s*q**(2*i) if i>=0 else 1)
    V['o',0]=(-1,0,-q*q,-q)
    return V
def free(m): return [(j,k) for j in range(2,m-1) for k in range(2,m-1) if (j-k)%3==2]
def build(m,V,sw):
    def st(j,k):
        e=j-k
        if e%3!=2: return 3*(e//3)
        if j==1 or (j,k) in sw: return e+1
        return e-2
    d=lambda *n: det([V[x] for x in n])
    stripes={}
    for j in range(1,m):
        for k in range(1,m): stripes.setdefault(st(j,k),[]).append((j,k))
    T=[]
    for i,cells in stripes.items():
        cnt={}
        for j,k in cells:
            Q=[('B',j),('B',j+1),('C',k),('C',k+1)]
            for v in Q: cnt.setdefault(frozenset(x for x in Q if x!=v),[]).append(v)
        for t,ops in cnt.items():
            if len(ops)==1:
                tt=sorted(t)
                if d(('A',i),*tt)*d(ops[0],*tt)>0: T.append(frozenset(t|{('A',i)}))   # far, by sign itself
    cnt={}
    for t in T:
        for v in t: cnt[t-{v}]=cnt.get(t-{v},0)+1
    assert max(cnt.values())<=2
    G=[t for t in cnt if cnt[t]==1]
    K=T+[g|{('o',0)} for g in G]
    assert len(set(K))==len(K)
    return frozenset(K)
def normals(vs):  # facet functionals, >=0 on the cone
    N=[]
    for i in range(4):
        r=[vs[j] for j in range(4) if j!=i]
        n=cross(*r); s=sum(a*b for a,b in zip(n,vs[i])); assert s!=0
        N.append(n if s>0 else tuple(-a for a in n))
    return N
def cross(a,b,c):
    R=[a,b,c]
    return tuple((-1)**i*det([[r[x] for x in range(4) if x!=i] for r in R]) for i in range(4))
dot=lambda a,b: sum(x*y for x,y in zip(a,b))
def pairs_ok(K,V):
    K=[sorted(t) for t in K]; N=[normals([V[x] for x in t]) for t in K]
    for a in range(len(K)):
        for b in range(a):
            F=N[a]+N[b]
            com=[i for i in range(4) if K[a][i] not in K[b]]  # coordinates that must vanish
            for tr in itertools.combinations(F,3):
                r=cross(*tr)
                if not any(r): continue
                for s in (1,-1):
                    v=tuple(s*x for x in r)
                    if all(dot(f,v)>=0 for f in F):
                        if any(dot(N[a][i],v)!=0 for i in com): return False
    return True
def pseudo(K,V):  # each triangle in two tetrahedra on opposite sides
    c={}
    for t in K:
        for v in t: c.setdefault(t-{v},[]).append(v)
    return all(len(o)==2 and det([V[x] for x in sorted(t)]+[V[o[0]]])*det([V[x] for x in sorted(t)]+[V[o[1]]])<0 for t,o in c.items())
def cover(K,V,q,trials):
    N=[normals([V[x] for x in t]) for t in map(sorted,K)]
    for _ in range(trials):
        v=[random.choice((-1,1))*random.randrange(1,q**random.randrange(1,12)) for _ in range(4)]
        if sum(all(dot(n,v)>=0 for n in f) for f in N)!=1: return False
    return True
random.seed(1)
for m in range(5,11):
    V=setup(m); fr=free(m)
    allch=[frozenset(s) for r in range(len(fr)+1) for s in itertools.combinations(fr,r)] if len(fr)<=5 else [frozenset(x for x in fr if random.random()<.5) for _ in range(20)]+[frozenset(),frozenset(fr)]
    allch=list(dict.fromkeys(allch)); Ks={}; cs=set()
    for n,s in enumerate(allch):
        K=build(m,V,s); Ks[K]=s; cs.add(frozenset().union(*K))
        assert pseudo(K,V) and cover(K,V,4*(m+1),20)
        for j,k in fr: assert ((j,k) in s)==any({('B',j),('C',k+1)}<=t for t in K)
        if m<=6: assert pairs_ok(K,V)
    print(m,'free',len(fr),'choices',len(allch),'different',len(Ks),'corner sets',len(cs),'V',len(next(iter(cs))),'tets',sorted({len(K) for K in Ks}),'all pairs' if m<=6 else '',flush=True)
# control: a damaged complex must fail
K=set(build(5,setup(5),frozenset())); t=next(iter(K)); K.remove(t); print('damaged rejected', not pseudo(K,setup(5)))
