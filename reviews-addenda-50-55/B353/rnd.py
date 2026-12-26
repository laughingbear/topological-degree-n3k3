# random real configurations: every rule must hold for their true members
import random
from core import *
import ctl_lib as c
rn=random.Random(77); tot=0;tp=0;uses=0;viol=0;fake=0;nf=0
def f(a,b): return Fr(rn.randint(int(a*10**6),int(b*10**6)),10**6)
t0=time.time();n=0
while time.time()-t0<400:
    plus=rn.random()<.6; K,R=rn.choice([(3,3),(4,3),(3,4),(4,3)])
    # tangent planes of a concave bowl, so that many pieces are used
    def piece(sx,sy):
        u,v=(f(-1,1),f(-1,1)); a=f(.05,2)*sx if plus else f(-2,2); b=f(.05,2)*sy if plus else f(-2,2)
        return [a,b,(a*a+b*b)*f(.2,.6)]
    P=[piece(1,1) for _ in range(K)];Q=[piece(1,-1) for _ in range(K+R-1)]
    X=[[f(.05,4),Fr(0)] for _ in range(R)]
    for x in X: x[1]=(1+x[0]*x[0])*f(-.4,.4)
    if len(set(x[0] for x in X))<R: continue
    mem=c.allmem(P,Q,X)
    if len(mem)<3: continue
    s,val,bad=c.track_signs(P,Q,X,mem,'full' if plus else 'free')
    if any(b[0]=='zero' for b in bad): continue
    assert not bad,bad
    a,b,d=c.check(s,val); n+=1;tot+=len(mem);tp+=a;viol+=b+d
    if n<=0: viol+=sum(all(val[abs(x)]*x<0 for x in cl) for cl in s.S_clauses())
    non=[m for m in itertools.product(range(K),range(K+R-1),range(R)) if m not in mem]
    s,val,_=c.track_signs(P,Q,X,mem+[rn.choice(non)],'full' if plus else 'free'); a,b,d=c.check(s,val); nf+=1; fake+=(b+d>0)
print('configs',n,'members',tot,'pair clauses',tp,'violations',viol,'| one false member added: caught',fake,'of',nf)
