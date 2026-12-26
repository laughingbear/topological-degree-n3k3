# reads lines "V k a b c d ..."; for every corner: b, cost c, Delta split by kind of edge of the hole: ends with lifetime 2 (normal) or not
import sys
from itertools import combinations
from collections import Counter,defaultdict
best=defaultdict(lambda:(-99,)); worst=defaultdict(int); K=Counter()
for l in open(sys.argv[1]):
    z=list(map(int,l.split()));V=z[0];F=[tuple(sorted(z[2+4*i:6+4*i])) for i in range(z[1])]
    dg=Counter(e for t in F for e in combinations(t,2)); at=defaultdict(list)
    for t in F:
        for v in t: at[v].append(t)
    for x in range(V):
        adj=defaultdict(set)
        for t in at[x]:
            for a,b in combinations([i for i in t if i!=x],2): adj[a].add(b);adj[b].add(a)
        es=[(a,b) for a in adj for b in adj[a] if a<b]; left={u:set(adj[u]) for u in adj}; st=[u for u in left if len(left[u])==3];D=[]
        while len(left)>4:
            u=st.pop()
            if u not in left or len(left[u])!=3: continue
            n=left.pop(u);D.append((u,*n))
            for w in n:
                left[w].discard(u)
                if len(left[w])==3: st.append(w)
        D.append(tuple(left)); s=Counter(tuple(sorted(e)) for q in D for e in combinations(q,2))
        dx=lambda u:dg[(min(u,x),max(u,x))]
        b=sum(dx(u)!=4 for u in adj); P=Counter()
        for e in es:
            d=dg[e];o=d-2+s[e]; w=(d!=4)-(o!=4)
            if w: P[(sum(dx(u)==4 for u in e),s[e] if s[e]<4 else 4,d if d<8 else 8,w)]+=1
        De=sum(k[3]*v for k,v in P.items()); K.update(P)
        nn=sum(v for k,v in P.items() if k[0]==2 and k[3]>0); worst[b]=max(worst[b],De)
        r=De/(b+1)
        if r>best['ratio'][0]: best['ratio']=(r,V,x,b,De,dict(P))
        if nn>best['nn'][0]: best['nn']=(nn,V,x,b,De,dict(P))
        if De>best['De'][0]: best['De']=(De,V,x,b,dict(P))
for k in best: print(k,best[k])
print('largest Delta by b',sorted(worst.items())); print('kinds (normal ends, s, degree in P, change)',K.most_common(30))
