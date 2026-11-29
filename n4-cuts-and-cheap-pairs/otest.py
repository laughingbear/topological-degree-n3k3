# Exact test of Conjecture O on C(V,4) in the chirotope relaxation (2026-11-28 evening).
# Conjecture O for polygons: if every hyperplane through 0 cuts at most 2m edges of the closed polygon C_0..C_{V-1},
# then |deg| <= m(m-1)/2.   SAT asks for a chirotope with  M_4(v) >= d at the view vertices  AND  "at most 2m cuts".
# Cut condition: every generic hyperplane can be pushed onto 3 of the vectors (a,b,c); the side of x is chi(a,b,c,x);
# the three vectors on the plane can go to either side (8 fills).  For all triples and fills: cyclic sign changes <= 2m.
# Every real map with at most 2m cuts and degree >= d satisfies all clauses, so UNSAT is a proof; SAT must be realised.
import sys, itertools, time, numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import t2enc
def cut_clauses(E,V,cap,top):
    cls=[]
    def xor(a,b):
        nonlocal top
        top+=1; y=top; cls.extend([[-y,a,b],[-y,-a,-b],[y,-a,b],[y,a,-b]]); return y
    for tri in itertools.combinations(range(V),3):
        lit={x:E.chi(tri+(x,)) for x in range(V) if x not in tri}
        for fill in itertools.product((1,-1),repeat=3):
            const=dict(zip(tri,fill)); ch=[]; fixed=0
            for x in range(V):
                y=(x+1)%V
                if x in const and y in const: fixed+=(const[x]!=const[y])
                elif x in const: ch.append(-lit[y]*const[x])       # change iff sign(y) != const
                elif y in const: ch.append(-lit[x]*const[y])
                else: ch.append(xor(lit[x],lit[y]))
            bound=cap-fixed
            if bound>=len(ch): continue
            if bound<0: cls.append([]); continue
            c=CardEnc.atmost(lits=ch,bound=bound,top_id=top,encoding=EncType.seqcounter); cls.extend(c.clauses); top=max(top,c.nv)
    return cls,top
def run(V,d,cap,views=None,want_model=False,assume=None):
    E=t2enc.Enc(V); allv=list(range(V)); views=allv if views is None else views; cls=[]
    full=[E.m4(allv,v) for v in views]; top=E.pool.top
    if d is not None:
        for p,m in full:
            c,top=E.atleast(p,m,d,top); cls+=c
    if cap is not None:
        c,top=cut_clauses(E,V,cap,top); cls+=c
    if any(len(c)==0 for c in cls): return 'unsat',0.0,None
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time()
    r=S.solve(assumptions=assume(E) if assume else []); mod=None
    if r and want_model:
        ms=set(S.get_model()); mod={k:(1 if v in ms else -1) for k,v in E.var.items()}
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
def real_assume(C):
    def f(E): return [v*int(np.sign(np.linalg.det(C[list(S)]))) for S,v in E.var.items()]
    return f
if __name__=="__main__":   # otest.py V cap d1 d2 ...   (cap = 2m; "none" = no cut condition)
    import json
    V=int(sys.argv[1]); cap=None if sys.argv[2]=="none" else int(sys.argv[2])
    for d in map(int,sys.argv[3:]):
        r,t,mod=run(V,d,cap,want_model=True)
        if mod is not None: json.dump(dict(V=V,cap=cap,d=d,chi=[[list(k),v] for k,v in mod.items()]),open(f"omodel_V{V}_cap{cap}_d{d}.json","w"))
        print(f"V = {V}  cuts <= {cap}  degree >= {d}: {r} ({t:.1f} s)",flush=True)
