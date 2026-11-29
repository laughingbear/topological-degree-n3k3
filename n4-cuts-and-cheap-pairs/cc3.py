# tighter (still sound) cheap-pair test: degree d at EVERY vertex; an "expensive" pair must be expensive seen from TWO views
import sys, time, json, t2enc
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def run(V,d,k):
    b=(V-3)//2; E=t2enc.Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,v) for v in allv]; subs=[]
    for j in range(V):
        jk=(j,(j+1)%V); lab=[x for x in allv if x not in jk]
        v1=lab[0]; v2=lab[len(lab)//2]
        subs.append((E.m4(lab,v1),E.m4(lab,v2)))
    sel=[E.new() for j in range(V)]; top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c; c,top=E.atleast(m,p,-d,top); cls+=c
    for s,pm in zip(sel,subs):
        for p,m in pm:
            c,top=E.atleast(m,p,b+1-d,top); cls+=[[-s]+cl for cl in c]
    c=CardEnc.atleast(lits=sel,bound=V-k,top_id=top,encoding=EncType.seqcounter); cls+=c.clauses
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); mod=None
    if r: ms=set(S.get_model()); mod={a:(1 if x in ms else -1) for a,x in E.var.items()}
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
if __name__=="__main__":
    V=int(sys.argv[1]); d=int(sys.argv[2])
    for k in map(int,sys.argv[3:]):
        r,t,mod=run(V,d,k); print(f"V = {V} degree {d} (tight test): at most {k} cheap pairs: {r} ({t:.1f} s)",flush=True)
        if mod: json.dump(dict(V=V,d=d,k=k,B=f"cheap{k}",chi=[[list(a),v] for a,v in mod.items()]),open(f"model_tight_V{V}_d{d}_k{k}.json","w"))
