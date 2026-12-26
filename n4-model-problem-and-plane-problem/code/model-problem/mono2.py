# Lemma 1*, Lemma 3 with (DIR) on builder files whose hubs got a free affine part w_x (exact)
import sys;sys.path[:0]=['/home/claude/blitzC/h10-build/p2','/home/claude/blitzC/h10-build']
from mono import *
from word import load,trace as tr0
import glob
fs=glob.glob('../h10-build/p2/B[3-9].txt')+glob.glob('../h10-build/p2/X*_8.txt')+['../h11-ruleout/TRACK33.txt']+glob.glob('../h10-build/p3/m*.txt')
rng=random.Random(3);T=time.time();tot=nc=0;h=collections.Counter();pp=0;bad=0
while time.time()-T<80:
    P,Q,X=load(rng.choice(fs));W0=tr0(P,Q,X);ys=[v[1] for _,v,_ in W0];s=rng.choice([0,F(1,10**4),F(1,100),F(1,4),F(9,10)])
    Y=[]
    for k,(t,hh) in enumerate(X):
        m1=min(p[0] for p in P)+t*min(q[0] for q in Q);pts=[v for (_,_,x),v,_ in W0 if x==k];c=rng.choice(pts) if pts else (0,0)
        n2=rng.choice([p[1]+t*q[1] for p in P for q in Q]);g=(s*m1*F(rng.randint(-1000,1000),1000),s*n2*F(rng.randint(-1000,1000),1000))
        Y.append((t,(g[0],g[1],hh-g[0]*c[0]-g[1]*c[1])))   # the hub keeps its value at one of its own points
    try:W=trace(P,Q,Y,ys[1],ys[-2])
    except (AssertionError,ZeroDivisionError):bad+=1;continue
    a,mr,ar=check(P,Q,Y,W,False);tot+=a;h[mr]+=1;nc+=1
print('configs',nc,'skipped',bad,'Lemma 1* checks',tot,'max runs',dict(sorted(h.items())))
