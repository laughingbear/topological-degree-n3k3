# (T2-adj) with a restricted set of view vertices: full degree at each view; each neighbouring pair {j,j+1} seen from every
# view not in the pair.  Fewer clauses than t2enc "adj", so UNSAT here still proves (T2-adj) at that V and degree.
import sys, time, t2enc
from pysat.solvers import Cadical153
def run(V,d,views,b=None):
    b=(V-3)//2 if b is None else b
    E=t2enc.Enc(V); allv=list(range(V)); cls=[]
    full=[E.m4(allv,v) for v in views]; subs=[]
    for j in range(V):
        jk=(j,(j+1)%V); lab=[x for x in allv if x not in jk]
        for w in views:
            if w in lab: subs.append(E.m4(lab,w))
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c; c,top=E.atleast(m,p,-d,top); cls+=c
    for p,m in subs:
        c,top=E.atleast(m,p,b+1-d,top); cls+=c
    if any(len(c)==0 for c in cls): return 'unsat',0.0
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); S.delete(); return ('sat' if r else 'unsat'),time.time()-t0
if __name__=="__main__":      # views.py V "v1,v2" [d ...]
    V=int(sys.argv[1]); views=list(map(int,sys.argv[2].split(","))); D=(V-1)*(V-3)//8 if V%2 else (V-2)*(V-4)//8
    ds=list(map(int,sys.argv[3:])) or sorted(range(D+2),key=lambda d:-abs(d-D/2))
    for d in ds:
        r,t=run(V,d,views); print(f"V = {V}  neighbouring pairs, views {views}, degree {d}: {r} ({t:.1f} s)",flush=True)
