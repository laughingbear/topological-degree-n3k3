# B464: own checks. rays->pair condition, exchange, table, z3 nonlinear proofs of each lemma from the raw pair/circle conditions
import random,itertools
from fractions import Fraction as F
from z3 import *
random.seed(464)
def R(): return F(random.randint(1,60),random.randint(1,60))
def S(): return F(random.randint(-60,60),random.randint(1,60))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
bad=0
def allowed(m1,m2,w,tau,x):
    (t1,p1,q1),(t2,p2,q2)=m1,m2
    a=dot(w,p1);b=dot(w,p2);c=dot(w,q1);d=dot(w,q2)
    P=(a==x) if p1==p2 else (a>x>b)
    Q=(c==tau) if q1==q2 else (d>tau>c)
    A=(tau==t1*x) if t1==t2 else (t1*x<tau<t2*x)   # open version for unshared
    return P and Q and A
cnt=0
for _ in range(200000):
    t1,t2,b1,b2,be1,be2,c1,c2,g1,g2=[R() for _ in range(10)]
    z,e,ch,x=S(),S(),S(),S()
    d=(z,e,-ch,x)
    r=lambda t,b,be,c,g:((0,0,1,t),(-1,-be,0,b),(1,-g,c,0))
    raw=all(dot(d,v)<0 for v in r(t1,b1,be1,c1,g1)) and all(dot(d,v)>0 for v in r(t2,b2,be2,c2,g2))
    m1=(t1,(-be1/b1,1/b1),(g1/c1,1/c1)); m2=(t2,(-be2/b2,1/b2),(g2/c2,1/c2))
    w=(-e,z)
    al=allowed(m1,m2,w,ch,x)
    # exchange: reflect, p<->q, t->1/t, tau<->x : allowed for (2->1)
    rf=lambda u:(-u[0],u[1]); ex=lambda m:(1/m[0],rf(m[2]),rf(m[1]))
    al2=allowed(ex(m2),ex(m1),rf(w),x,ch)
    if raw!=al or al!=al2: bad+=1
    cnt+=al
print("pair cond/exchange mismatches",bad,"allowed cases",cnt)
# table
rows={}
def row(e,A,B,O):
    if e<A and e<B: return 'N2'
    if e>A and e>B: return 'N1'
    if A<e<B:
        return 'Mc' if O<A else 'V' if O<e else "V'" if O<B else 'Mr'
    return 'Mr*' if O<B else "W'" if O<e else 'W' if O<A else 'Mc*'
def I(s,t,H):return [(s,t,H)]
from collections import Counter
C=Counter()
for perm in itertools.permutations([0,10,20,30]):
    e,A,B,O=perm; k=row(e,A,B,O); C[k]+=1
    t={('p','q'):e,("p'",'q'):A,('p',"q'"):B,("p'","q'"):O}
    # exact lemma hypotheses with hits at midpoints
    if k=='N2': g=min(A,B)-1;h=e+1; ok= e<h<=g<B and h<A
    if k=='N1': h=e-1;g=max(A,B)+1; ok= B<g<=h<e and A<h
    if k in('Mc','Mc*'):
        q1,q2=("q","q'") if k=='Mc' else ("q'","q")
        ok= t['p',q1]<t['p',q2] and t["p'",q2]<t["p'",q1]
    if k in('Mr','Mr*'):
        p1,p2=("p'","p") if k=='Mr' else ("p","p'")
        ok= t[p1,'q']<t[p2,'q'] and t[p2,"q'"]<t[p1,"q'"]
    if k=='V': ok=A<O<e<e+1<B
    if k=="V'": ok=A<e-1<e<O<B
    if k=='W': ok=B<e-1<e<O<A
    if k=="W'": ok=B<O<e<e+1<A
    assert ok,(perm,k)
print("table rows",dict(C),sum(C.values()))
# z3: raw statements, everything unknown. Coordinates: GL2 so that farthest p =(1,0), farthest q=(0,1); others in open first quadrant, left-to-right = decreasing first/second ratio
n=itertools.count()
def V(k): return [Real('v%d'%next(n)) for _ in range(k)]
def dt(a,b): return a[0]*b[0]+a[1]*b[1]
def near(a,b): return a[0]*b[1]-a[1]*b[0]>0   # a left of b
def alw(m1,m2,D):
    (t1,p1,q1),(t2,p2,q2)=m1,m2; w=D[:2];tau=D[2];x=D[3]
    r=[x>0]
    r+= [dt(w,p1)==x] if p1 is p2 else [dt(w,p1)>x, x>dt(w,p2)]
    r+= [dt(w,q1)==tau] if q1 is q2 else [dt(w,q2)>tau,tau>dt(w,q1)]
    r+= [t1*x<=tau,tau<=t2*x]      # weak hubs: weaker hypothesis, so stronger lemma
    return r
def prove(name,cons):
    s=SolverFor('QF_NRA'); s.set('timeout',120000); s.add(cons); print(name,s.check(),flush=True)
def mirrorless():
    pf=[RealVal(1),RealVal(0)];qf=[RealVal(0),RealVal(1)]
    p,q=V(2),V(2); t,h=V(2)
    base=[t>0,h>0]+[c>0 for c in p+q]
    # Fact 1: order p,q,q' (p=(1,0),q'=(0,1)); v with v.q=v.q'=1 -> v.p=(1-q1)/q0 
    for same in (0,1):
        o=pf if same else V(2)
        D=[Real('x%d'%next(n)) for _ in range(3)]+[RealVal(1)]
        prove("F1i same_p=%d"%same,base+[h>t]+alw((t,pf,q),(h,o,qf),D)+[h*(1-q[1])<=q[0]])
        prove("F1ii same_p=%d"%same,base+[h<t]+alw((h,o,qf),(t,pf,q),D)+[h*(1-q[1])>=q[0]])
        o=qf if same else V(2)
        # Fact 2: order p'=(1,0),p,q=(0,1); p=l p'+m q ; v.q=(1-l)/(m h)
        prove("F2i same_q=%d"%same,base+[h>t]+alw((t,p,qf),(h,pf,o),D)+[1-p[0]>=p[1]*h])
        prove("F2ii same_q=%d"%same,base+[h<t]+alw((h,pf,o),(t,p,qf),D)+[1-p[0]<=p[1]*h])
    def add(a,b): return [x+y for x,y in zip(a,b)]
    def conc(kind):
        p1,q1=pf,qf; qs=V(2); ps=V(2)
        e,A,B,O,a=V(5)
        l,m=p; sg,rh=q
        # used pairs only: Fact1 on (A,O), Fact2 on (B,a)
        base=[e>0,A>0,B>0,O>0,a>0,l>0,m>0,sg>0,rh>0,near(p,q)]
        Ds=[[Real('y%d'%next(n)) for _ in range(4)] for _ in range(4)]
        D12,D23,DA,DB=Ds
        DA[3]=RealVal(1);DB[3]=RealVal(1)
        mO=(O,p1,q1);me=(e,p,q);ma=(a,p1,qs);mA=(A,p1,q);mB=(B,p,q1)
        if kind=='V': c=[A<O,O<e,e<a,a<B]+alw(mO,me,D12)+alw(me,ma,D23)+alw(mO,ma,add(D12,D23))+alw(mA,mO,DA)+alw(ma,mB,DB)
        if kind=='W': c=[B<a,a<e,e<O,O<A]+alw(ma,me,D12)+alw(me,mO,D23)+alw(ma,mO,add(D12,D23))+alw(mO,mA,DA)+alw(mB,ma,DB)
        mh=(a,ps,q1)  # hub of q'
        if kind=="V'": c=[A<a,a<e,e<O,O<B]+alw(mh,me,D12)+alw(me,mO,D23)+alw(mh,mO,add(D12,D23))+alw(mA,mh,DA)+alw(mO,mB,DB)
        if kind=="W'": c=[B<O,O<e,e<a,a<A]+alw(mO,me,D12)+alw(me,mh,D23)+alw(mO,mh,add(D12,D23))+alw(mh,mA,DA)+alw(mB,mO,DB)
        return base+c
    for k in ('V','W',"V'","W'"): prove(k,conc(k))
    # N with the facts' conclusions replaced by the raw D's
    e,A,B,g,h=V(5); l,m=p; sg,rh=q
    b=[z>0 for z in (e,A,B,g,h,l,m,sg,rh)]+[near(p,q)]
    qg,ph=V(2),V(2)
    D=[[Real('z%d'%next(n)) for _ in range(3)]+[RealVal(1)] for _ in range(3)]
    mh=(h,ph,qf);mg=(g,pf,qg);me=(e,p,q);mA=(A,pf,q);mB=(B,p,qf)
    prove('N2',b+[e<h,h<=g,g<B,h<A]+alw(me,mh,D[0])+alw(mh,mA,D[1])+alw(mg,mB,D[2]))
    prove('N1',b+[B<g,g<=h,h<e,A<h]+alw(mh,me,D[0])+alw(mA,mh,D[1])+alw(mB,mg,D[2]))
mirrorless()
