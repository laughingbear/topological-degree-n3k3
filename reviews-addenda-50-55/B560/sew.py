# Theorem 11.1, one step: stripes, cones, exchanges (a),(b),(c without d) ; count degrees of (added, old) pairs
import itertools,collections,sys
def step(n):
    m=4*n; tets=set(); 
    B=collections.defaultdict(list)
    for i in range(m):
        for j in range(i+1,m):
            s={i,(i+1)%m,j,(j+1)%m}
            if len(s)<4: continue
            k=((i+j)+2)//4 # sum 4k-2..4k+1
            # sums mod m : i+j mod m
            sm=(i+j)%m; k=((sm+2)%m)//4
            B[k].append((frozenset(s),sm,(i,j)))
    K=set()
    w=lambda k:('w',k)
    assert len(B)==n
    border={}
    for k,L in B.items():
        c=collections.Counter()
        for s,_,_ in L:
            for t in itertools.combinations(sorted(s),3): c[frozenset(t)]+=1
        bd={t for t,x in c.items() if x==1}; border[k]=bd
        for t in bd: K.add(t|{w(k)})
    cnt=0
    for k,L in B.items():
        for s,sm,(i,j) in L:
            r=(sm-(4*k-2))%m
            if r not in (0,3): continue
            if {1,2}<=s: continue
            a,b=frozenset({i,j}),frozenset({(i+1)%m,(j+1)%m})
            g,f=(a,b) if r==0 else (b,a)
            f0,f1=sorted(f)
            t0=g|{f0,w(k)}; t1=g|{f1,w(k)}
            assert t0 in K and t1 in K
            K-={t0,t1}
            g0,g1=sorted(g)
            K|={f|g, f|{g0,w(k)}, f|{g1,w(k)}}; cnt+=1
    # closed check
    c=collections.Counter(frozenset(t) for s in K for t in itertools.combinations(s,3))
    assert set(c.values())=={2}
    deg=collections.Counter(frozenset(e) for s in K for e in itertools.combinations(s,2))
    d=collections.Counter(); old=collections.Counter()
    for e,x in deg.items():
        ty=sum(isinstance(v,tuple) for v in e)
        (d if ty==1 else old)[x]+=1
    return cnt,len([1 for e in deg if sum(isinstance(v,tuple) for v in e)==1]),d,old
for n in (6,8,12,16,24): 
    c,pairs,d,old=step(n); print(n,'exch',c,4*n*n-5*n+1,'added-old pairs',pairs,4*n*n,'not deg6:',pairs-d[6],'per n',(pairs-d[6])/n, 'old deg',{k:old[k] for k in (3,4,5,6)})
