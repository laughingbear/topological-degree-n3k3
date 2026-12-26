# independent check of geo.sweep: brute-force Gamma at random heights; plus whole-family count vs Theorem 6 word "ab" (r<=5)
import random,time
from fractions import Fraction as F
from geo import conf,sweep,gx,ev
import bisect
rng=random.Random(9);t=time.time();n1=bad=0;mxr=0
while time.time()-t<25:
    P,Q,X=conf(rng,rng.randint(2,7),rng.randint(2,6),True,rng.choice([0,.3,1,3]))
    S=sweep(P,Q,X);ys=[s[0] for s in S[1:]]
    for _ in range(5):
        y=(ys[rng.randrange(len(ys))] if ys else F(0))+F(rng.randint(-1000,1000),rng.choice([7,997,10**5]))
        s=S[bisect.bisect_right(ys,y)]; v1=min(gx(P,Q,x,y) for x in X)
        l=s[4];n1+=1;v=(v1,y)
        ok=l[0]*y+l[1]==v1 and ev(P[s[1]],v)==min(ev(p,v) for p in P) and ev(Q[s[2]],v)==min(ev(q,v) for q in Q)
        F_=[ev(P[s[1]],v)+ev(Q[s[2]],v)-ev(x,v) for x in X]
        ok=ok and max(F_)==0==F_[s[3]]
        bad+=not ok
print('heights',n1,'bad',bad)
