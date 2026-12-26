# Lemma 1 and 2 on random disturbances of builder files (exact)
from lem1 import *
import glob,time
fs=glob.glob('../h10-build/p2/B[3-8].txt')+glob.glob('../h10-build/p2/X*_8.txt')+['../h11-ruleout/TRACK33.txt']+glob.glob('../h10-build/p3/m*.txt')
rng=random.Random(5);T=time.time();tot=nc=mx=0;h=collections.Counter()
while time.time()-T<100:
    P,Q,X=load(rng.choice(fs));s=rng.choice([1e-3,1e-2,.1,.5,2])
    j=lambda r:tuple(c*F(2.718281828**rng.gauss(0,s*(1 if k<2 else .05))) for k,c in enumerate(r))
    X=[(t*F(2.718281828**rng.gauss(0,s)),hh+F(rng.gauss(0,s))) for t,hh in X]
    C=([j(p) for p in P],[j(q) for q in Q],X)
    try:a=check(C);b=check(rev(C))
    except ZeroDivisionError:continue
    tot+=a[0]+b[0];nc+=1;mx=max(mx,a[1],b[1]);r=runs(a[3])[1];h[r[0] if r else 0]+=1
print('configs',nc,'checks',tot,'max runs line/east cell',mx,'max runs wall pairs',dict(sorted(h.items())))
