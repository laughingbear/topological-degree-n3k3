import itertools,random
from collections import defaultdict
from p822 import rays,stripes,bd,det4
def p822(m,M=1):
    R=rays(m,M);S=stripes(m);K=[]
    for i in S:
        for f,o in bd(S[i]).items():
            a=det4([R[x] for x in f]+[R['A',i]]);b=det4([R[x] for x in f]+[R[o]])
            assert a and b
            if a*b>0: K.append(f+(('A',i),))
    K=[tuple(sorted(t)) for t in K]
    return K+[tuple(sorted(f+(('O',0),))) for f in bd(K)]
def cyclic(n):
    return [tuple(sorted((i,i+1,j%n,(j+1)%n))) for i in range(n-1) for j in range(i+2,n) if (j+1)%n!=i]
def polys(a,b):
    return [tuple(sorted((('x',i),('x',(i+1)%a),('y',j),('y',(j+1)%b)))) for i in range(a) for j in range(b)]
def sewn(n,seed):
    r=random.Random(seed);K=set(cyclic(6));e=None
    # universal edges of cyclic(6): {i,i+1}
    e=(0,1)
    for x in range(6,n):
        st=[t for t in K if e[0] in t and e[1] in t]; assert len(st)==x-2,(len(st),x)
        keep=r.choice(st); rem=[t for t in st if t!=keep]
        new=[tuple(sorted(f+(x,))) for f in bd(rem)]
        K-=set(rem);K|=set(new); e=(r.choice(e),x)
    return list(K)
def flips(n,steps,seed):
    """substitute family: random 2-3 / 3-2 moves from the cyclic sphere, number of tetrahedra kept >= start-10% """
    r=random.Random(seed);K=set(cyclic(n));F0=len(K)
    tri=defaultdict(set);edg=defaultdict(set)
    def ad(t):
        K.add(t)
        for f in itertools.combinations(t,3): tri[f].add(t)
        for f in itertools.combinations(t,2): edg[f].add(t)
    def rm(t):
        K.discard(t)
        for f in itertools.combinations(t,3): tri[f].discard(t)
        for f in itertools.combinations(t,2):
            edg[f].discard(t)
    for t in list(K): ad(t)
    L=list(K)
    for _ in range(steps):
        t=r.choice(L)
        if t not in K: L=list(K);t=r.choice(L)
        f=t[:(k:=r.randrange(4))]+t[k+1:];a,b=tri[f];x=(set(a)-set(f)).pop();y=(set(b)-set(f)).pop();xy=(min(x,y),max(x,y))
        if not edg[xy]:
            rm(a);rm(b)
            for g in itertools.combinations(f,2): ad(tuple(sorted(g+xy)))
        else:
            for g in itertools.combinations(f,2):
                if len(edg[g])==3 and len(K)>0.9*F0:
                    z=(set(f)-set(g)).pop();h=tuple(sorted(xy+(z,)))
                    if tri[h]: continue
                    o=list(edg[g])
                    if {v for q in o for v in q}!=set(f)|set(xy): continue
                    for q in o: rm(q)
                    for w in g: ad(tuple(sorted(h+(w,))))
                    break
    return list(K)
def check(K):
    tri=defaultdict(int);E=set();V=set()
    for t in K:
        assert len(set(t))==4
        for f in itertools.combinations(t,3): tri[f]+=1
        for f in itertools.combinations(t,2): E.add(f)
        V|=set(t)
    assert len(set(K))==len(K) and all(v==2 for v in tri.values()),'not closed'
    assert len(E)-len(V)==len(K),(len(E),len(V),len(K))
    for v in V: # link = 2-sphere: connected closed surface with chi 2 (edges ok), vertex links cycles
        T=[tuple(x for x in t if x!=v) for t in K if v in t]
        ve={x for t in T for x in t};ee={f for t in T for f in itertools.combinations(t,2)}
        assert len(ve)-len(ee)+len(T)==2
        for u in ve:
            es=[tuple(x for x in t if x!=u) for t in T if u in t];nb=defaultdict(list)
            for a,b in es: nb[a].append(b);nb[b].append(a)
            assert all(len(x)==2 for x in nb.values())
            s=es[0][0];p=None;c=s;n=0
            while True:
                q=[x for x in nb[c] if x!=p] ;p,c=c,q[0];n+=1
                if c==s: break
            assert n==len(nb)
    return len(V),len(E),len(K)
def feats(K,seed=0):
    r=random.Random(seed)
    deg=defaultdict(int);tr=set();V=set()
    for t in K:
        V|=set(t)
        for f in itertools.combinations(t,2): deg[f]+=1
        for f in itertools.combinations(t,3): tr.add(f)
    n=len(V);F=len(K);nb=defaultdict(list)
    for (a,b),d in deg.items(): nb[a].append((d,b));nb[b].append((d,a))
    def U(k,mode):
        s=0
        for v in V:
            L=nb[v][:];r.shuffle(L);L.sort(key=lambda x:-x[0])
            T=[t for t in K if v in t]
            if mode=='lo' and len(L)>k: # greedy ties: choose tied ones covering most (upper estimate of coverage)
                c=L[k-1][0];B={b for d,b in L if d>c};tie=[b for d,b in L if d==c]
                while len(B)<k:
                    un=[t for t in T if not B&set(t)-{v}]
                    b=max(tie,key=lambda b:sum(b in t for t in un));tie.remove(b);B.add(b)
            else: B={b for d,b in L[:k]}
            s+=sum(1 for t in T if not (B&set(t)))
        return s
    dg=lambda a,b:deg[(a,b) if (a,b) in deg else (b,a)]
    N8=0;
    for t in K:
        a,b,c,d=t
        if not any(min(dg(*p),dg(*q))>=8 for p,q in(((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))): N8+=1
    tl=[max(dg(*f) for f in itertools.combinations(t,2)) for t in tr]
    out=dict(V=n,F=F,U8=U(8,'r')/n**2,U8lo=U(8,'lo')/n**2,
      T8le=sum(x<=8 for x in tl)/n**2,T8lt=sum(x<8 for x in tl)/n**2,N8=N8/F,two=1-U(2,'r')/(4*F))
    # cover 90% greedily by edges
    left=set(K);inc=defaultdict(set)
    for t in K:
        for f in itertools.combinations(t,2): inc[f].add(t)
    import heapq
    h=[(-len(s),e) for e,s in inc.items()];heapq.heapify(h);c=0
    while len(left)>0.1*F:
        d,e=heapq.heappop(h);k=len(inc[e]&left)
        if k!=-d: heapq.heappush(h,(-k,e));continue
        left-=inc[e];c+=1
    out['cover']=c/n
    return out
if __name__=='__main__':
    def go(name,K):
        check(K) if len(K)<3000 else None
        f=feats(K);print(name.ljust(16),' '.join(f'{k}={v:.3f}' if isinstance(v,float) else f'{k}={v}' for k,v in f.items()),flush=True)
    for m in (3,4,8,16,30,46): go('P822 m=%d'%m,p822(m))
    for n in (12,40,140): go('cyclic',cyclic(n))
    for n in (12,40,140): go('sewn',sewn(n,1))
    for n in (6,20,64): go('two polygons',polys(n,n))
    for n in (20,60,120): go('flip(substitute)',flips(n,40*n*n,1))
