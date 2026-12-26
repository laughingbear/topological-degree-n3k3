# exact z3 tests of Facts 1,2, Lemmas V,W,V',W' written from section 1 definitions only
import random, z3, collections
from fractions import Fraction as F
random.seed(465)
R=lambda f: z3.RealVal(str(f))
def cons(D,m1,m2):
    w1,w2,tau,x=D; t1,p1,q1=m1; t2,p2,q2=m2
    d=lambda u:w1*R(u[0])+w2*R(u[1])
    c=[]
    c+= [d(p1)==x] if p1==p2 else [d(p1)>x, x>d(p2)]
    c+= [d(q1)==tau] if q1==q2 else [d(q2)>tau, tau>d(q1)]
    c+= [tau==R(t1)*x] if t1==t2 else [tau>R(t1)*x, tau<R(t2)*x]
    return c
def V(s): return [z3.Real(s+str(i)) for i in range(4)]
def sat(c):
    s=z3.Solver(); s.add(c); return s.check()==z3.sat
def pairok(a,b): return sat(cons(V('d'),a,b))
def nocircle(a,b,c):
    D,E=V('d'),V('e'); return sat(cons(D,a,b)+cons(E,b,c)+cons([i+j for i,j in zip(D,E)],a,c))
def fr(lo,hi): return F(random.randint(int(lo*60),int(hi*60)),60)
def corners(np,nq):
    # near -> far ; slope beta/gamma increasing
    b=sorted(random.sample(range(1,200),np)); g=sorted(random.sample(range(1,200),nq))
    s=lambda:F(1,1)*random.choice([F(1,8),F(1,3),F(1,2),1,F(3,2),2,3,7])*F(random.randint(20,40),30)
    P=[];Q=[]
    for x in b: k=s(); P.append((-F(x,40)*k,k))
    for x in g: k=s(); Q.append((F(x,40)*k,k))
    return P,Q
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def line(u,v):  # vec with vec.u=vec.v=1
    d=cross(u,v); return ((v[1]-u[1])/d,(u[0]-v[0])/d)
dot=lambda a,b:a[0]*b[0]+a[1]*b[1]
sc=lambda t,u:(t*u[0],t*u[1])
def tms(k):
    while 1:
        t=[random.choice([F(1,6),F(1,2),1,2,5])*F(random.randint(20,60),30) for _ in range(k)]
        if len(set(t))==k: return sorted(t)
C=collections.Counter()
for _ in range(6000):
    P,Q=corners(2,2); p,pp=P; q,qq=Q; t,h=random.sample(tms(2),2)
    po=random.choice(P); m=(t,p,q); m2=(h,po,qq)
    a,b=(m,m2) if t<h else (m2,m)
    if pairok(a,b):
        z=dot(line(q,qq),sc(h,p)); C['F1',h>t]+=1
        assert (z>1)==(h>t) and z!=1
    qo=random.choice(Q); m2=(h,pp,qo); a,b=(m,m2) if t<h else (m2,m)
    if pairok(a,b):
        z=dot(line(sc(h,pp),sc(h,p)),q); C['F2',h>t]+=1
        assert (z<1)==(h>t) and z!=1
print(C)
def lemma(name):
    P,Q=corners(3,3)
    p,pp=P[0],P[1]; q,qq=Q[0],Q[1]
    s=random.choice([Q[2],(F(-1,1)*0+fr(1,5),fr(1,5))]) # q*
    r=random.choice([P[2],(-fr(1,5),fr(1,5))])
    T=tms(5)
    L=line(q,qq)
    if name in('V','Vm'):
        A,x2,x3,x4,B=T
    else: B,x2,x3,x4,A=T
    if name=='V': O,e,a=x2,x3,x4; ms=[(O,pp,qq),(e,p,q),(a,pp,s)]
    if name=='W': a,e,O=x2,x3,x4; ms=[(a,pp,s),(e,p,q),(O,pp,qq)]
    if name=='Vm': h,e,O=x2,x3,x4; ms=[(h,r,qq),(e,p,q),(O,pp,qq)]
    if name=='Wm': O,e,h=x2,x3,x4; ms=[(O,pp,qq),(e,p,q),(h,r,qq)]
    # hypotheses straight from the two facts, all pairs among the members involved
    f1=lambda t,q1p,h: (dot(L,sc(h,q1p))>1)==(h>t)          # member (t,p*,q), h in H_q'
    f2=lambda t,qx,h: (dot(line(sc(h,pp),sc(h,p)),qx)<1)==(h>t) # member (t,p,qx), h in H_p'
    if name in('V','W'): hyp=f1(A,pp,O) and f2(B,qq,a)
    else: hyp=f2(B,qq,O) and f1(A,pp,h)
    return hyp,ms
for nm in ('V','W','Vm','Wm'):
    n=cf=0;ctl=[0,0]
    tries=0
    while n<500 and tries<200000:
        tries+=1
        hyp,ms=lemma(nm)
        if hyp:
            n+=1
            if all(pairok(x,y) for x,y in((ms[0],ms[1]),(ms[1],ms[2]),(ms[0],ms[2]))): cf+=1
            assert not nocircle(*ms),(nm,ms)
        elif ctl[0]<150:
            ctl[0]+=1; ctl[1]+=nocircle(*ms)
    print(nm,'hyp cases',n,'pairwise uncrossed',cf,'control (hyp false): tested, nocircle',ctl,flush=True)
