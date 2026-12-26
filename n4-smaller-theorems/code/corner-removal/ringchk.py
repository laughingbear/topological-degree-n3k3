import sys
from itertools import combinations
n=g=0;per={}
for l in open(sys.argv[1]):
    z=list(map(int,l.split()));V=z[0];F=[tuple(sorted(z[2+4*i:6+4*i])) for i in range(z[1])]; ring={}
    for t in F:
        for e in combinations(t,2): ring.setdefault(e,set()).update(set(t)-set(e))
    k=lambda a,b:ring[(min(a,b),max(a,b))]
    for x in range(V):
        N=[u for u in range(V) if u!=x and len(k(x,u))==4]; Ex={frozenset(c) for t in F if x in t for c in combinations([i for i in t if i!=x],2)}
        for u,v in combinations(N,2):
            if len(k(u,v))!=5: continue
            pq=[c for c in combinations([i for i in range(V) if i not in(x,u,v)],2) if all(frozenset(y) in Ex for y in combinations((u,v)+c,2))]
            if len(pq)!=1: continue   # edge uv lies in exactly one hole tetrahedron
            p,q=pq[0]; a=k(x,u)-{p,q,v}; b=k(x,v)-{p,q,u}; n+=1; g+=k(u,v)=={x,p,q}|a|b and len(a)==len(b)==1; per[(z[1],id(l),x,p,q)]=1
print('real edges of degree 5 with both ends normal, in one hole tetrahedron:',n,'; ring = x,p,q + the two fan neighbours:',g)
