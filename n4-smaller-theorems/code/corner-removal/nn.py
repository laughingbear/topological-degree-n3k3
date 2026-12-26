import sys
from itertools import combinations
from collections import Counter,defaultdict
H=defaultdict(Counter); H1=defaultdict(Counter); mx=Counter(); m1=defaultdict(int); mt=defaultdict(int)
for l in open(sys.argv[1]):
    z=list(map(int,l.split()));V=z[0];F=[tuple(sorted(z[2+4*i:6+4*i])) for i in range(z[1])]
    dg=Counter(e for t in F for e in combinations(t,2)); at=defaultdict(list); ring=defaultdict(set)
    for t in F:
        for e in combinations(t,2): ring[e]|=set(t)-set(e)
    d=lambda a,b:dg[(min(a,b),max(a,b))]
    for x in range(V):
        b=sum(d(x,u)!=4 for u in range(V) if u!=x); c2=c1=0
        for u in range(V):
            if u==x or d(x,u)!=4: continue
            R=ring[(min(u,x),max(u,x))]
            # hole at x uses the diagonal pq; v,v' are the two ring corners with s(uv)=1. In the ring, the two diagonals: pq is the one for which {p,q,u,v} lies in the hole = pairwise joined around x
            lk=lambda a,c:any(x in t and a in t and c in t for t in F) if 0 else None
            r=sorted(R); 
            opp=None
            tr=[set(t)-{x,u} for t in F if x in t and u in t]
            a=r[0]; nb=[next(iter(s-{a})) for s in tr if a in s]; o=[y for y in r if y!=a and y not in nb][0]
            D1=(a,o);D2=tuple(nb)
            inlink=lambda p,q:any((x in t and p in t and q in t) for t in Fx)
            Fx=[t for t in F if x in t]
            pq=D1 if inlink(*D1) else D2; vv=D2 if pq==D1 else D1
            for v in vv:
                k=d(u,v)
                if d(x,v)==4:
                    if u<v: H[V][k]+=1; c2+=k==5
                else: H1[V][k]+=1; c1+=k==5
        m1[b]=max(m1[b],c1); mt[b]=max(mt[b],c2)
        ex=c1
for V in sorted(H): print(V,'both normal:',sorted(H[V].items()),' one normal:',sorted(H1[V].items()))
print('max number of degree-5 edges, one normal, by b',sorted(m1.items())); print('both normal',sorted(mt.items()))
