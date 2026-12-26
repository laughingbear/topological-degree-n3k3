# Same problem, normal form (without loss): GL2 on (c1,c2) keeping orientation, shear (c3,c4)+=linear(c1,c2),
# positive scaling of each corner, shift of time:
#   p'=(1,0,0,0), q'=(0,1,0,0), p=(1,-1,p3,p4), q=(-c,1,q3,q4), 0<c<1, t_e=0.
# [det(p,p')>0, det(p,q')>0 give p=(a,-b); scale q' so that a=b, scale p so that a=1; q=(-c,d), scale d=1; det(p,q)=1-c>0]
import sys,time
from z3 import *
import circ
def corner2(n,norm):
    R=RealVal; c=Real('c')
    return {'P':[R(1),R(0),R(0),R(0)],'Q':[R(0),R(1),R(0),R(0)],
            'p':[R(1),R(-1),Real('p3'),Real('p4')],'q':[-c,R(1),Real('q3'),Real('q4')]}.get(n) or [Real(f'{n}{k}') for k in range(4)]
circ.corner=corner2
def cons(n,pairs,circle=True,extra=True):
    o,m,ci=circ.L[n]
    if not extra:   # forget the free second corner of the member a / h: fewer hypotheses, stronger statement
        m=dict(m); k='a' if 'a' in m else 'h'; m[k]=tuple(x for x in m[k] if x not in('qs','ps'))
    s,C,T,D=circ.build(o,m,pairs,ci,forbid=circle)
    return s+[T['e']==0, Real('c')>0, Real('c')<1]
def run(c,sec,tac):
    t=time.time()
    S={'nra':lambda:SolverFor('QF_NRA'),'smt':lambda:SimpleSolver(),'nlsat':lambda:Then('simplify','solve-eqs','purify-arith','elim-term-ite','tseitin-cnf','nlsat').solver()}[tac]()
    S.set('timeout',sec*1000); S.add(c); r=S.check(); return r,round(time.time()-t,2),(S.model() if r==sat else None)
if __name__=='__main__':
    tac=sys.argv[1]; sec=int(sys.argv[2]); ex=sys.argv[3]=='full'
    for n in sys.argv[4:] or circ.L:
        o=circ.L[n][0]
        r=run(cons(n,[(o[0],o[1]),(o[3],o[4])],True,ex),sec,tac); print(tac,sys.argv[3],n,r[0],r[1],flush=True)
