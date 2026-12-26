# Lemma 3 as an inequality for every sphere of tetrahedra: P822 spheres, cyclic, random stellar/flip spheres
import itertools,random
from collections import defaultdict,Counter
from r_sph import sphere
def check(K,name,rnd):
    deg=Counter();at=defaultdict(set)
    for t in K:
        for e in itertools.combinations(t,2): deg[frozenset(e)]+=1; at[e[0]].add(frozenset(e)); at[e[1]].add(frozenset(e))
    V=len(at);mx=0;star=0
    for k in (1,2,3,5,8):
        top={}
        for a in at:
            L=list(at[a]);rnd.shuffle(L);top[a]=set(sorted(L,key=lambda e:-deg[e])[:k])
        busy=set().union(*top.values())
        U=sum(1 for t in K for a in t if not any(frozenset((a,b)) in top[a] for b in t if b!=a))
        # star case, exact: all four corners have own busy edge, no two opposite busy edges
        opp=lambda t:[(frozenset((t[0],t[i])),frozenset(set(t)-{t[0],t[i]})) for i in (1,2,3)]
        g=[t for t in K if all(any(frozenset((a,b)) in top[a] for b in t if b!=a) for a in t)]
        st=[t for t in g if not any(e in busy and f in busy for e,f in opp(t))]
        assert len(busy)<=k*V and len(st)<=4*k*V and len(K)-len(g)<=U
        for D in range(1,V):
            ND=sum(1 for t in K if not any(deg[e]>=D and deg[f]>=D for e,f in opp(t)))
            assert ND<=U+4*k*V+D*k*V; mx=max(mx,ND/(U+4*k*V+D*k*V))
        star=max(star,len(st)/(4*k*V))
    return V,len(K),max(deg.values()),round(mx,3),round(star,3)
rnd=random.Random(3)
for m in (4,6,8,12): 
    q,X,K=sphere(m,1);print('P822',m,check(K,'',rnd))
for n in (8,14,24):
    K=[tuple(sorted({i,(i+1)%n,j,(j+1)%n})) for i in range(n) for j in range(i+2,n) if len({i,(i+1)%n,j,(j+1)%n})==4]
    K=list(set(K));print('cyclic',n,check(K,'',rnd))
for r in range(12):
    K=[t for t in itertools.combinations(range(5),4)];n=5
    for _ in range(rnd.choice([10,25,40])):   # random 1-4 moves followed by random 2-3 moves
        t=K.pop(rnd.randrange(len(K)));K+=[tuple(sorted(set(t)-{a}|{n})) for a in t];n+=1
        for _ in range(6):
            adj=defaultdict(list)
            for t in K:
                for a in t: adj[frozenset(t)-{a}].append(a)
            E={frozenset(e) for t in K for e in itertools.combinations(t,2)}
            c=[(f,x) for f,x in adj.items() if frozenset(x) not in E]
            if not c: break
            f,x=rnd.choice(c);K=[t for t in K if not f<=set(t)]+[tuple(sorted(set(f)-{a}|set(x))) for a in f]
    print('random',check(K,'',rnd))
