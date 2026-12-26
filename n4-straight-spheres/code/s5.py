from s4 import *
rng=random.Random(11); seen=0
for m in range(5,14):
    for off in (0,1,2):
        cnt=[0]
        def ch(j,k):
            if 2<=j<=m-2 and 2<=k<=m-2:
                cnt[0]+=1; return rng.random()<.5
            return j==1
        res=set(); fail=0; ks=set()
        for rep in range(4 if m<9 else 2):
            cnt[0]=0
            X,K,na,nb,neg,sw=sphere(m,3,off,ch)
            if nb or neg: fail+=1; continue
            res.add(check(X,K,rng,6)[:3]+(tuple(check(X,K,rng,4)[3]),)); ks.add(frozenset(frozenset(t) for t in K))
        print("m",m,"off",off,"free switches",cnt[0],"fail",fail,"V,E,F,cover",res,"different",len(ks))
