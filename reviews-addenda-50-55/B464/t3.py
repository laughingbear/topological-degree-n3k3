# exact search: crossing-free 5-member configurations for V,W,V',W'; is the triple always a circle? plus N/M hunting
import random,sys
from fractions import Fraction as F
from z3 import *
seed=int(sys.argv[1]);T=float(sys.argv[2]);random.seed(seed)
import time
q_=lambda f:RealVal(str(f))
def cons(m1,m2,w,tau,x):
    (t1,p1,q1),(t2,p2,q2)=m1,m2
    dt=lambda u:w[0]*q_(u[0])+w[1]*q_(u[1])
    r=[x>0]
    r+=[dt(p1)==x] if p1==p2 else [dt(p1)>x,x>dt(p2)]
    r+=[dt(q1)==tau] if q1==q2 else [dt(q2)>tau,tau>dt(q1)]
    r+=[tau==q_(t1)*x] if t1==t2 else [tau>q_(t1)*x,tau<q_(t2)*x]
    return r
D1=Reals('a b c d');D2=Reals('e f g h');one=RealVal(1)
def free(m1,m2):
    if m1[0]>m2[0]: m1,m2=m2,m1
    s=SolverFor('QF_LRA');s.add(cons(m1,m2,D1[:2],D1[2],one)+[]);return s.check()==sat
def circ(ms):
    a,b,c=sorted(ms); s=SolverFor('QF_LRA')
    D=[x+y for x,y in zip(D1,D2)]
    s.add(cons(a,b,D1[:2],D1[2],D1[3])+cons(b,c,D2[:2],D2[2],D2[3])+cons(a,c,D[:2],D[2],D[3]));return s.check()==unsat
def rs(sc): return F(round(1000*2**random.uniform(-sc,sc))+1,1000)
def sample(kind,sc):
    # basis p'=(1,0), q'=(0,1) after GL2 (allowed: conditions are GL2 invariant); others by cone order
    l,m,s,r=[rs(sc) for _ in range(4)]
    if l*r<=m*s: l,m,s,r=s,r,l,m
    if l*r==m*s: return None
    ts=sorted({rs(sc) for _ in range(5)})
    if len(ts)<5: return None
    order={'V':'AOeaB','W':'BaeOA',"V'":'AaeOB',"W'":'BOeaA'}[kind]
    t=dict(zip(order,ts)); P,Q=(l,m),(s,r);Pp,Qp=(F(1),F(0)),(F(0),F(1))
    # necessary conditions (a),(b) as filter only (derived from pairs), saves time
    vp=(1-r)/s  # v.p' for line(q,q')
    if kind in('V','W'):
        u=random.choice([-1,0,1])  # q* : far beyond q', between, near
        qs=random.choice([(s*rs(sc),r*rs(sc)),(F(0)-rs(sc)*F(1,5),rs(sc)),(rs(sc),rs(sc))])
        ma=(t['a'],Pp,qs)
    else:
        ps=random.choice([(l*rs(sc),m*rs(sc)),(rs(sc),-rs(sc)*F(1,5)),(rs(sc),rs(sc))])
        ma=(t['a'],ps,Qp)
    ms=dict(A=(t['A'],Pp,Q),B=(t['B'],P,Qp),e=(t['e'],P,Q),O=(t['O'],Pp,Qp),a=ma)
    # order: all p's left of all q's : needs a common half-plane; p* left of q, q* right of p
    x=ma[2] if kind in('V','W') else ma[1]
    cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
    if kind in('V','W'):
        if cr(P,x)<=0 or cr(Pp,x)<=0: return None
    elif cr(x,Q)<=0 or cr(x,Qp)<=0: return None
    return ms
st=time.time();res={}
while time.time()-st<T:
    kind=random.choice(['V','W',"V'","W'"]);sc=random.choice([.3,.6,1,2,4,8])
    ms=sample(kind,sc)
    if ms is None: continue
    need=[('O','A'),('a','B')] if kind in('V','W') else [('O','B'),('a','A')]
    import itertools as I
    prs=need+[z for z in I.combinations('eABOa',2) if z not in need and z[::-1] not in need]
    good=0
    for i,(x,y) in enumerate(prs):
        if not free(ms[x],ms[y]): break
        good+=1
    r=res.setdefault(kind,[0,0,0,0]);r[0]+=1
    if good>=2: r[1]+=1
    if good==10: r[2]+=1
    if good>=2:
        c=circ([ms['e'],ms['O'],ms['a']])
        if not c: r[3]+=1;print('COUNTEREXAMPLE',kind,ms,flush=True)
print(seed,'[tried, needed pairs ok, all 10 free, NOT circle]',res)
