from real import *
rng=random.Random(9); n1=0
for i in range(12):
    P=grow(rng.choice([9,10,11]),rng,1500) or cyc(10,rng); N=len(P); chi=chi_of(P); sd=sides(chi,N)
    for p,q in it.permutations(range(N),2):
        fq=[set(T)-{p} for T,ab in sd.items() if p in T and q not in T and frozenset([q]) in ab]   # p+t, only q beyond
        for T,ab in sd.items():
            if frozenset((p,q)) in ab:
                S=tuple(sorted(T+(p,q))); m=dict(zip(S,split6(chi,S))); ac={x for x in T if m[x]==m[p]}; assert len(ac)==2
                for t in C(T,3):
                    if set(t) in fq: assert ac<=set(t); n1+=1
print('triangles of ball tetrahedra on fan q, all contain the pair split off with p:',n1)
