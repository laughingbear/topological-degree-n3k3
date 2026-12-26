# exact: T of P822 rule 3 cut by w+x=1 ; G same for all choices; number of corners of G
import sys; sys.argv=['x']
src=open('/home/claude/lean707/B362/fan.py').read().split("random.seed(1)")[0]; exec(src)
for m in range(5,9):
    V=setup(m); fr=free(m); Gs=set(); nT=set()
    for r in range(len(fr)+1):
        for s in itertools.combinations(fr,r):
            K=build(m,V,set(s)); o=('o',0)
            Gs.add(frozenset(t-{o} for t in K if o in t)); T=[t for t in K if o not in t]; nT.add(len(T))
            c=frozenset().union(*T)
            assert all(V[v][0]+V[v][2]>0 for v in c)
    G=next(iter(Gs)); print(m,len(fr),'G same',len(Gs)==1,'corners of G',len(frozenset().union(*G)),'corners of T',len(c),'tets T',nT)
