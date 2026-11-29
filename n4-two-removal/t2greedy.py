# Exact test of the GREEDY rule on C(V,4):
#     if vertex 0 is a cheapest single vertex to remove, then {V-1,0} or {0,1} is a cheap pair (cost <= b = floor((V-3)/2)).
# SAT asks for a counterexample of degree d:  M_4 = d everywhere;  each one-vertex-removed polytope has one degree
# (equalities);  deg(without 0) >= deg(without j) for all j  (0 is a cheapest vertex);  and both pairs cost >= b+1.
# UNSAT for every d = proof of the rule at this V (the polytope's rotations move any vertex to 0).
import sys, time, t2enc
from pysat.solvers import Cadical153
def run(V,d,b,want_model=False):
    E=t2enc.Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,v) for v in range(V)]
    one=[]
    for j in range(V):
        lab=[x for x in allv if x!=j]; one.append([E.m4(lab,v) for v in lab])
    two=[]
    for jk in ((V-1,0),(0,1)):
        lab=[x for x in allv if x not in jk]; two+= [E.m4(lab,v) for v in lab]
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c
        c,top=E.atleast(m,p,-d,top); cls+=c
    for L in one:
        p0,m0=L[0]
        for p,m in L[1:]:
            c,top=E.atleast(p+m0,m+p0,0,top); cls+=c
            c,top=E.atleast(m+p0,p+m0,0,top); cls+=c
    p0,m0=one[0][0]
    for j in range(1,V):
        p,m=one[j][0]; c,top=E.atleast(p0+m,m0+p,0,top); cls+=c        # deg(without 0) >= deg(without j)
    for p,m in two:
        c,top=E.atleast(m,p,b+1-d,top); cls+=c
    if any(len(c)==0 for c in cls): return 'unsat',0.0,None
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); mod=None
    if r and want_model:
        ms=set(S.get_model()); mod={k:(1 if v in ms else -1) for k,v in E.var.items()}
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
if __name__=="__main__":
    V=int(sys.argv[1]); b=(V-3)//2
    for d in map(int,sys.argv[2:]):
        r,t,_=run(V,d,b); print(f"V = {V}  greedy rule, bound b = {b}  degree {d}: {r}  ({t:.1f} s)",flush=True)
