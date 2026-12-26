# exact counting checks of the two theorems on lists of tetrahedra
import sys
from itertools import combinations
from collections import Counter,defaultdict
N=0; M=defaultdict(lambda:-99); ncor=0; bad=[]
for l in open(sys.argv[1]):
    z=list(map(int,l.split()));V=z[0];F=[tuple(sorted(z[2+4*i:6+4*i])) for i in range(z[1])]
    dg=Counter(e for t in F for e in combinations(t,2)); at=defaultdict(list)
    for t in F:
        for v in t: at[v].append(t)
    beta=sum(d!=4 for d in dg.values()); h=Counter(dg.values()); N+=1; tot=0
    for x in range(V):
        ncor+=1; adj=defaultdict(set)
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
        D.append(tuple(left)); s=Counter(tuple(sorted(e)) for q in D for e in combinations(q,2)); life=Counter(u for q in D for u in q)
        for u in adj: assert dg[(min(u,x),max(u,x))]==life[u]+2
        ex={u for u in adj if life[u]!=2}; b=len(ex); P0=P1=P2=0; s1=0; pqs=[]
        for e in es:
            k=sum(u in ex for u in e); d=dg[e];o=d-2+s[e]
            if k==1 and s[e]==1: s1+=1
            if k==1 and s[e] not in(1,2): bad.append(('s of mixed edge',V,x,e))
            w=(d!=4)-(o!=4)
            if w>0: 
                if k==2:P0+=1
                elif k==1:P1+=1
                else:
                    P2+=1; T=[q for q in D if e[0] in q and e[1] in q][0]; pq=tuple(sorted(set(T)-set(e))); pqs.append(pq)
                    if s[pq]!=3 or not set(pq)<=ex or d!=5: bad.append(('nn',V,x,e,s[pq],d))
            tot+=w
        if len(set(pqs))!=len(pqs): bad.append(('two on one pq',V,x))
        c=b+sum((dg[e]!=4)-(dg[e]-2+s[e]!=4) for e in es)
        for n,v in (('c/b',c/b),('P0/b',P0/b),('mixed s=1 / b',s1/b),('P1/b',P1/b),('P2',P2),('(P0+P1+P2)/b',(P0+P1+P2)/b)): M[n]=max(M[n],v)
        tot+=b
    M['sum c / beta']=max(M['sum c / beta'],tot/beta); assert tot<=2*beta+3*h[3]+5*h[5]
print(N,'shapes',ncor,'corners',dict(M)); print('failures',len(bad),bad[:5])
