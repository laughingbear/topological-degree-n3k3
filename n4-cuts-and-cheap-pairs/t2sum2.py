# copy of claude/code/topdeg4/t2/t2sum2.py (two-view test of the sum of neighbouring-pair costs), model always saved
import sys, time, json, t2enc
from pysat.solvers import Cadical153
def run(V,d,B,w=None,want_model=False):
    w=V//2 if w is None else w
    E=t2enc.Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,0),E.m4(allv,w)]; P=[]; M=[]
    for j in range(V):
        jk=(j,(j+1)%V); lab=[x for x in allv if x not in jk]; v=w if 0 in jk else 0
        p,m=E.m4(lab,v); P+=p; M+=m
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c; c,top=E.atleast(m,p,-d,top); cls+=c
    c,top=E.atleast(M,P,B+1-V*d,top); cls+=c
    if any(len(c)==0 for c in cls): return 'unsat',0.0,None
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); mod=None
    if r and want_model:
        ms=set(S.get_model()); mod={k:(1 if x in ms else -1) for k,x in E.var.items()}
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
if __name__=="__main__":
    V=int(sys.argv[1]); B=int(sys.argv[2])
    for d in map(int,sys.argv[3:]):
        r,t,mod=run(V,d,B,want_model=True)
        if mod is not None: json.dump(dict(V=V,B=B,d=d,chi=[[list(k),v] for k,v in mod.items()]),open(f"model_sum_V{V}_B{B}_d{d}.json","w"))
        print(f"V = {V} sum >= {B+1} at degree {d}: {r} ({t:.1f} s)",flush=True)
