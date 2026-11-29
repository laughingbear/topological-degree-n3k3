# Exact test of the AVERAGED statement on C(V,4):
#     sum over the V neighbouring pairs {j,j+1} of  [deg(map) - deg(map without j,j+1)]  <=  B     (B = V(V-3)/2 by default)
# SAT asks for a map of degree d with sum >= B+1:  M_4(v) = d at every vertex;  for each j the smaller polytope has the same
# M_4 at every vertex (equalities);  and  sum_j M_4(reference vertex of j)  <=  V d - B - 1.   UNSAT = no such map (proof).
import sys, time, t2enc
from pysat.solvers import Cadical153
def run(V,d,B,want_model=False):
    E=t2enc.Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,v) for v in range(V)]
    subs=[]
    for j in range(V):
        lab=[x for x in allv if x not in (j,(j+1)%V)]
        subs.append([E.m4(lab,v) for v in lab])
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c
        c,top=E.atleast(m,p,-d,top); cls+=c
    P=[]; M=[]
    for L in subs:
        p0,m0=L[0]; P+=p0; M+=m0
        for p,m in L[1:]:
            c,top=E.atleast(p+m0,m+p0,0,top); cls+=c
            c,top=E.atleast(m+p0,p+m0,0,top); cls+=c
    c,top=E.atleast(M,P,B+1-V*d,top); cls+=c
    if any(len(c)==0 for c in cls): return 'unsat',0.0,None
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); mod=None
    if r and want_model:
        ms=set(S.get_model()); mod={k:(1 if v in ms else -1) for k,v in E.var.items()}
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
if __name__=="__main__":       # t2sum.py V shift d1 d2 ...     B = V(V-3)/2 + shift
    V=int(sys.argv[1]); B=V*(V-3)//2+int(sys.argv[2])
    for d in map(int,sys.argv[3:]):
        r,t,_=run(V,d,B); print(f"V = {V}  sum of neighbouring-pair costs <= {B}?  degree {d}: {'counterexample candidate (sat)' if r=='sat' else 'unsat (holds)'}  ({t:.1f} s)",flush=True)
