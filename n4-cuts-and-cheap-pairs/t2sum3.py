# tighter (still sound) version of t2sum2: degree d at EVERY vertex, and the sum condition for several pairs of views
import sys, time, json, t2enc
from pysat.solvers import Cadical153
def run(V,d,B,viewpairs):
    E=t2enc.Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,v) for v in allv]; sums=[]
    for (v0,w) in viewpairs:
        P=[]; M=[]
        for j in range(V):
            jk=(j,(j+1)%V); lab=[x for x in allv if x not in jk]; v=v0 if v0 not in jk else w
            p,m=E.m4(lab,v); P+=p; M+=m
        sums.append((P,M))
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c; c,top=E.atleast(m,p,-d,top); cls+=c
    for P,M in sums:
        c,top=E.atleast(M,P,B+1-V*d,top); cls+=c
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); mod=None
    if r: ms=set(S.get_model()); mod={k:(1 if x in ms else -1) for k,x in E.var.items()}
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
if __name__=="__main__":
    V=int(sys.argv[1]); B=int(sys.argv[2]); d=int(sys.argv[3]); nv=int(sys.argv[4])
    vp=[(0,V//2),(3,V//2+3),(5,V//2+5),(1,V//2+1)][:nv]
    r,t,mod=run(V,d,B,vp)
    if mod is not None: json.dump(dict(V=V,B=f"{B}x{nv}",d=d,chi=[[list(k),v] for k,v in mod.items()]),open(f"model_sum3_V{V}_B{B}_d{d}_n{nv}.json","w"))
    print(f"V = {V} sum >= {B+1} at degree {d} (degree at all vertices, {nv} view pairs): {r} ({t:.1f} s)",flush=True)
