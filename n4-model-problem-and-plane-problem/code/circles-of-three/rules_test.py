# EXACT tests of the ingredients (fractions + z3). signs (+): p=(-beta,1)/b , q=(gamma,1)/c ; farther p = larger beta ; farther q = larger gamma
import random,itertools,collections
from fractions import Fraction as F
from z3 import *
def rq(x): return Q(x.numerator,x.denominator)
def allowed(m1,m2,v):  # m=(t,p,q) with p,q tuples ; v=(w0,w1,tau,x)
    w0,w1,tau,x=v;o=[]
    dot=lambda a:rq(a[0])*w0+rq(a[1])*w1
    def ge(a,b,eq): o.append(a==b if eq else a>b)
    sp,sq,st=m1[1]==m2[1],m1[2]==m2[2],m1[0]==m2[0]
    ge(dot(m1[1]),x,sp);ge(x,dot(m2[1]),sp);ge(tau,dot(m1[2]),sq);ge(dot(m2[2]),tau,sq)
    ge(tau,rq(m1[0])*x,st);ge(rq(m2[0])*x,tau,st);return o
def vec(n): return [Real(n+str(i)) for i in range(4)]
def nocross(m1,m2):
    S=Solver();v=vec('d');S.add(allowed(m1,m2,v)+[v[3]==1]);return S.check()==sat
def free3(m1,m2,m3):
    S=Solver();u=vec('u');w=vec('w');S.add(allowed(m1,m2,u)+allowed(m2,m3,w)+allowed(m1,m3,[u[i]+w[i] for i in range(4)])+[u[3]>0,w[3]>0]);return S.check()==sat
def line(a,b):  # v with v.a=v.b=1
    D=a[0]*b[1]-a[1]*b[0]; return ((b[1]-a[1])/D,(a[0]-b[0])/D)
dt=lambda v,a:v[0]*a[0]+v[1]*a[1]
sc=lambda t,a:(t*a[0],t*a[1])
R=random.Random(5)
def rnd(): return F(R.randint(1,60),R.randint(1,60))
def rp():
    b,be=rnd(),rnd();return (-be/b,1/b)
def rqv():
    c,g=rnd(),rnd();return (g/c,1/c)
farP=lambda a,b: -a[0]/a[1]>-b[0]/b[1]
farQ=lambda a,b: a[0]/a[1]>b[0]/b[1]
cnt=collections.Counter()
N=0
while min(cnt['V'],cnt['Vm'],cnt['W'],cnt['Wm'])<400 and N<4000000:
    N+=1
    p2,p=rp(),rp();q2,q3,q1=rqv(),rqv(),rqv()
    if not farP(p,p2) or not farQ(q3,q2) or len({q1,q2,q3})<3: continue
    ts=sorted({rnd() for _ in range(3)})
    if len(ts)<3: continue
    t1,t2,t3=ts
    below=lambda a,l:dt(l,a)<=1
    # W : T1=(t1,p,q1) T2=(t2,p2,q2) T3=(t3,p,q3): p2 on/above line(p,q3) at t1 ; p on/below line(q2,q3) at t3
    if cnt['W']<400 and dt(line(sc(t1,p),q3),sc(t1,p2))>=1 and dt(line(q2,q3),sc(t3,p))<=1:
        a,b,c=(t1,p,q1),(t2,p2,q2),(t3,p,q3)
        cnt['W']+=1
        nc=nocross(a,b) and nocross(b,c) and nocross(a,c); cnt['W crossingfree']+=nc
        if free3(a,b,c): cnt['W VIOLATION']+=1; print('W viol',a,b,c)
    # V : T3=(t1,p,q3) first, T2=(t2,p2,q2), T1=(t3,p,q1): p2 on/below line(p,q3) at last time ; p on/above line(q2,q3) at first time
    if cnt['V']<400 and dt(line(sc(t3,p),q3),sc(t3,p2))<=1 and dt(line(q2,q3),sc(t1,p))>=1:
        a,b,c=(t1,p,q3),(t2,p2,q2),(t3,p,q1)
        cnt['V']+=1;nc=nocross(a,b) and nocross(b,c) and nocross(a,c); cnt['V crossingfree']+=nc
        if free3(a,b,c): cnt['V VIOLATION']+=1; print('V viol',a,b,c)
    # mirrors: shared far q (=q3), inner (p2,q2), outer p, extra p1
    p1=rp()
    if p1 in(p,p2): continue
    # W' : T1=(t1,p,q3), T2=(t2,p2,q2), T3=(t3,p1,q3): p2 above.. mirror: q2 on/above? conditions: at t3 q2 on/above line(p,q3) ; at t1 q3 on/below line(p,p2)
    if cnt['Wm']<400 and dt(line(sc(t3,p),q3),q2)>=1 and dt(line(sc(t1,p),sc(t1,p2)),q3)<=1:
        a,b,c=(t1,p,q3),(t2,p2,q2),(t3,p1,q3)
        cnt['Wm']+=1;nc=nocross(a,b) and nocross(b,c) and nocross(a,c); cnt['Wm crossingfree']+=nc
        if free3(a,b,c): cnt['Wm VIOLATION']+=1
    # V' : T1=(t1,p1,q3), T2=(t2,p2,q2), T3=(t3,p,q3): at t1 q2 on/below line(p,q3); at t3 q3 on/above line(p,p2)
    if cnt['Vm']<400 and dt(line(sc(t1,p),q3),q2)<=1 and dt(line(sc(t3,p),sc(t3,p2)),q3)>=1:
        a,b,c=(t1,p1,q3),(t2,p2,q2),(t3,p,q3)
        cnt['Vm']+=1;nc=nocross(a,b) and nocross(b,c) and nocross(a,c); cnt['Vm crossingfree']+=nc
        if free3(a,b,c): cnt['Vm VIOLATION']+=1
print(N,dict(cnt))
