import ctl_lib as c, itertools, glob, random
from core import *
rn=random.Random(2)
for fn in sorted(glob.glob('/home/claude/blitzC/h12-prover/out/s3*.txt')):
    P,Q,X=c.load(fn); M=set(c.allmem(P,Q,X)); best=(0,)
    K,R=len(P),len(X)
    for pp in itertools.permutations(range(K)):
        for xx in itertools.permutations(range(R)):
            # choose q's greedily: best injective assignment by brute force
            for qq in itertools.permutations(range(len(Q))):
                n=sum((pp[k],qq[k+x],xx[x]) in M for k in range(K) for x in range(R))
                if n>best[0]: best=(n,pp,qq,xx)
    print(fn[-14:],'all members',len(M),'best track',best,'t order',sorted(range(R),key=lambda i:X[i][0]),flush=True)
    if best[0]==K*R:
        n,pp,qq,xx=best; P=[P[i] for i in pp];Q=[Q[i] for i in qq];X=[X[i] for i in xx]
        w=[(k,k+x,x) for k in range(K) for x in range(R)]; e=Fr(1,10**6)
        while True:
            Z=c.rnd_move(P,Q,X,e,rn)
            if all(c.ismem(*Z,*m) for m in w): break
            e/=100
        s,val,bad=c.track_signs(*Z,w,'full'); print('   rules',len(bad),c.check(s,val),flush=True)
