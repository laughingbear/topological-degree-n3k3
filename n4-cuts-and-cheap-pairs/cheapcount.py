# How many neighbouring pairs MUST be cheap (cost a_j <= b)?   Exact test in the chirotope relaxation, two views.
#   run(V,d,k): is there a sign pattern of degree d (seen from the views 0 and w) with AT MOST k cheap pairs, i.e. at least
#   V-k pairs j with  d - M_4(v_j on the polytope without j, j+1) >= b+1   (v_j = 0, or w for the two pairs containing 0)?
#   Every real map with at most k cheap pairs satisfies the clauses, so UNSAT proves "at least k+1 cheap pairs" at degree d.
#   k = 0 is the one-view/two-view form of (T2-adj).   SAT = candidate only (realise it).
import sys, time, json, t2enc
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def build(V,d,k,w=None,allviews=False):
    w=V//2 if w is None else w; b=(V-3)//2
    E=t2enc.Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,v) for v in (allv if allviews else (0,w))]; subs=[]
    for j in range(V):
        jk=(j,(j+1)%V); lab=[x for x in allv if x not in jk]; subs.append(E.m4(lab,w if 0 in jk else 0))
    sel=[E.new() for j in range(V)]            # sel_j true  =>  pair j is expensive
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c; c,top=E.atleast(m,p,-d,top); cls+=c
    for s,(p,m) in zip(sel,subs):
        c,top=E.atleast(m,p,b+1-d,top)         # M_4 on the smaller polytope <= d-b-1
        cls+=[[-s]+cl for cl in c]
    if k>0:
        c=CardEnc.atleast(lits=sel,bound=V-k,top_id=top,encoding=EncType.seqcounter); cls+=c.clauses; top=max(top,c.nv)
    else: cls+=[[s] for s in sel]
    return E,cls,sel
def run(V,d,k,want_model=False,allviews=False):
    E,cls,sel=build(V,d,k,allviews=allviews)
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time(); r=S.solve(); mod=None
    if r and want_model:
        ms=set(S.get_model()); mod=dict(chi={k_:(1 if x in ms else -1) for k_,x in E.var.items()},exp=[j for j,s in enumerate(sel) if s in ms])
    S.delete(); return ('sat' if r else 'unsat'),time.time()-t0,mod
def mincheap(V,d,kmax=None,log=None):
    """smallest k with SAT (linear search upward: the UNSAT answers are the theorem)"""
    kmax=V if kmax is None else kmax
    for k in range(0,kmax+1):
        r,t,mod=run(V,d,k,want_model=True)
        print(f"V = {V} degree {d}: at most {k} cheap pairs: {r} ({t:.1f} s)",flush=True)
        if r=='sat':
            json.dump(dict(V=V,d=d,k=k,B=f"cheap{k}",chi=[[list(a),v] for a,v in mod["chi"].items()],expensive=mod["exp"]),open(f"model_cheap_V{V}_d{d}_k{k}.json","w"))
            return k
    return None
if __name__=="__main__":      # cheapcount.py V d1 d2 ...
    V=int(sys.argv[1])
    for d in map(int,sys.argv[2:]):
        k=mincheap(V,d); print(f"RESULT V = {V} degree {d}: every map has at least {k} cheap pairs (relaxation: candidate with exactly {k})",flush=True)
