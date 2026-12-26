# V' again (x normalised), Lemma M by z3 nonlinear
from z3 import *
import itertools
n=itertools.count()
def V(k): return [Real('v%d'%next(n)) for _ in range(k)]
def dt(a,b): return a[0]*b[0]+a[1]*b[1]
def near(a,b): return a[0]*b[1]-a[1]*b[0]>0
def alw(m1,m2,D):
    (t1,p1,q1),(t2,p2,q2)=m1,m2; w=D[:2];tau=D[2];x=D[3]
    r=[] if is_rational_value(x) else [x>0]
    r+= [dt(w,p1)==x] if p1 is p2 else [dt(w,p1)>x, x>dt(w,p2)]
    r+= [dt(w,q1)==tau] if q1 is q2 else [dt(w,q2)>tau,tau>dt(w,q1)]
    return r+[t1*x<=tau,tau<=t2*x]
pf=[RealVal(1),RealVal(0)];qf=[RealVal(0),RealVal(1)]
def prove(name,cons,to=200):
    for tac in ('nl','smt'):
        s=Tactic('qfnra-nlsat').solver() if tac=='nl' else Solver()
        s.set('timeout',to*1000); s.add(cons); r=s.check(); print(name,tac,r,flush=True)
        if r!=unknown: return
p,q=V(2),V(2); ps=V(2); e,A,B,O,a=V(5)
D=[V(3)+[RealVal(1)] for _ in range(4)]
base=[z>0 for z in (e,A,B,O,a,*p,*q)]+[near(p,q)]
for nx in (0,1):   # normalise x of D12 or of D23
    X=V(1)[0]; D12=list(D[0]);D23=list(D[1]); (D23 if nx==0 else D12)[3]=X
    s=[x+y for x,y in zip(D12,D23)]
    mO=(O,pf,qf);me=(e,p,q);mh=(a,ps,qf);mA=(A,pf,q);mB=(B,p,qf)
    prove("V' norm%d"%nx,base+[X>0,A<a,a<e,e<O,O<B]+alw(mh,me,D12)+alw(me,mO,D23)+alw(mh,mO,s)+alw(mA,mh,D[2])+alw(mO,mB,D[3]))
# exchange form of V' = V in mirrored names has been proved; here M.
# columns: q''=(0,1); p1,p2 left of q1,q2, all in y... use half-plane: q1,q2,p1,p2 have first coordinate >0, and p_i left of q_j
p1,p2,q1,q2,o1,o2=[V(2) for _ in range(6)]; t11,t12,t21,t22,h,hh=V(6)
b=[z>0 for z in (t11,t12,t21,t22,h,hh)]+[u[0]>0 for u in (p1,p2,q1,q2)]+[near(x,y) for x in (p1,p2) for y in (q1,q2)]
E=[V(3)+[RealVal(1)] for _ in range(4)]
c=b+[t11<h,h<t12,t22<hh,hh<t21]+alw((t11,p1,q1),(h,o1,qf),E[0])+alw((h,o1,qf),(t12,p1,q2),E[1])+alw((t22,p2,q2),(hh,o2,qf),E[2])+alw((hh,o2,qf),(t21,p2,q1),E[3])
prove('M columns',c)
p3=pf
b=[z>0 for z in (t11,t12,t21,t22,h,hh)]+[u[1]>0 for u in (p1,p2,q1,q2)]+[near(x,y) for x in (p1,p2) for y in (q1,q2)]
c=b+[t11<h,h<t21,t22<hh,hh<t12]+alw((t11,p1,q1),(h,pf,o1),E[0])+alw((h,pf,o1),(t21,p2,q1),E[1])+alw((t22,p2,q2),(hh,pf,o2),E[2])+alw((hh,pf,o2),(t12,p1,q2),E[3])
prove('M rows',c)
