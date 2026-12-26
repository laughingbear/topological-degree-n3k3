from shapes import *
rng=np.random.default_rng(1);K={}
for V in (7,8,9,10):
    ks=set()
    for r in range(40):
        X,F=walk(start(V,rng),rng,300);ks.add(key(F,V))
        for p,q in I.permutations(range(V),2):
            R,N=star(X,F,p,q)
            assert len(N)==max(0,len(R)-3),(R,N)
    print(V,len(ks))
