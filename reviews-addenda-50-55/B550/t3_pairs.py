# Rule R, Lemma R2 against the full pair test (4 or 6 corners, random, exact). Also: P944 Fact 1 = Phi(h)>0 ; 'hubs between' wording
from lib import *
random.seed(550)
R=lambda n=9:F(random.randint(-4*n,4*n),4)
def corner(): return (R(),F(-1),R(),R())
def cone(up,uq):
    l,m=F(random.randint(1,12),4),F(random.randint(1,12),4); return (l*up[0]+m*uq[0],l*up[1]+m*uq[1])
st=dict(pairs=0,free=0,viol=0,atH=0,shared=0,R2=0,R2viol=0)
bad=None
for it in range(2500):
    p,q_=corner(),corner()
    if p[0]==q_[0]: continue
    u=cone(p,q_); r=(u[0],u[1],R(),R()); s_=(R(),random.choice([F(-1),F(1)]),R(),R())
    t=R();h=R()
    if t==h: continue
    C={'t':(0,0,1,t),'h':(0,0,1,h),'p':p,'q':q_,'r':r,'s':s_}
    sh=random.random()<.3; T2=('h','r','p') if sh else ('h','r','s')
    st['pairs']+=1
    if pair(('t','p','q'),T2,C) is None: continue
    st['free']+=1; st['shared']+=sh
    a0,a1=Phi(p,q_,r,t),Phi(p,q_,r,h)
    ok=max(a0,a1)>0 if h>t else min(a0,a1)<0
    st['viol']+=not ok
    atH=(a1>0) if h>t else (a1<0)
    if not atH:
        st['atH']+=1
        if bad is None and not sh: bad=(t,h,p,q_,r,s_)
print(st); print('example where Phi has the wrong sign AT h (t,h,p,q,r,s)=',[str(x) if not isinstance(x,tuple) else tuple(map(str,x)) for x in bad])
n=v=tr=0
while n<150 and tr<20000:
    tr+=1
    p,q_=corner(),corner()
    if p[0]==q_[0]: continue
    u=cone(p,q_); r=(u[0],u[1],R(),R()); ts=sorted(R() for _ in range(4))
    if len(set(ts))<4: continue
    i=random.choice([1,2]); t=ts[i]; o=[x for x in ts if x!=t]
    f0=[Phi(p,q_,r,x) for x in o]
    C={'t':(0,0,1,t),'p':p,'q':q_,'r':r}
    good=True
    for k,x in enumerate(o):
        C['h%d'%k]=(0,0,1,x); C['s%d'%k]=corner()
        if pair(('t','p','q'),('h%d'%k,'r','s%d'%k),C) is None: good=False;break
    if not good: continue
    n+=1
    v+=any((f>0)!=(x>t) for f,x in zip(f0,o))
print('Lemma R2 cases',n,'violations',v,'tries',tr)
# Fact 1 of P944 against Phi in signs (+)
m=0
for _ in range(3000):
    P=lambda:F(random.randint(1,40),4)
    be,b=P(),P(); g1,c1=P(),P(); g2=g1+P(); c2=P(); h=P()
    B=(F(-1),-be,F(0),b); Q=(F(1),-g1,c1,F(0)); Q1=(F(1),-g2,c2,F(0))
    pp=(-be/b,1/b); q1=(g1/c1,1/c1); q2=(g2/c2,1/c2); D=q1[0]*q2[1]-q1[1]*q2[0]
    vv=((q2[1]-q1[1])/D,(q1[0]-q2[0])/D)
    m+= (h*dot(vv,pp)>1)!=(Phi(B,Q,Q1,h)>0)
print('Fact 1 form versus Phi(h)>0: disagreements',m,'of 3000')
