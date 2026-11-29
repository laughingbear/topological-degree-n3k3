#!/usr/bin/env python3
"""Referee's SAT queries.  One query per call; prints one line.
  q.py cut V CAP D [solver]        : M_4(v) >= D at every vertex, at most CAP cuts          (CAP = none: no cut condition)
  q.py cheap V D K [solver]        : degree D from views 0 and V//2, at most K cheap pairs (selectors, views as in CLAIMS E)
  q.py cheapall V D K [solver]     : same, degree D at EVERY vertex (stronger, still sound)
  q.py sum V D S [solver]          : degree D from views 0 and V//2, sum of pair costs >= S
  optional env PROOF=file : write a DRUP proof (glucose4 only);  CNF=file : dump the CNF."""
import sys, os, json
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import renc
def build(kind,V,*a):
    F=renc.Chiro(V); allv=list(range(V)); w=V//2; b=(V-3)//2; sel=None
    if kind=="cut":
        cap,d=a
        for v in allv: F.deg_ge(allv,v,d)
        if cap is not None: F.cuts_at_most(cap)
    elif kind in ("cheap","cheapall"):
        d,k=a
        for v in (allv if kind=="cheapall" else (0,w)): F.deg_eq(allv,v,d)
        sel=[]
        for j in range(V):
            pair=(j,(j+1)%V); lab=[x for x in allv if x not in pair]; s=F.new(); sel.append(s)
            F.deg_le(lab, w if 0 in pair else 0, d-b-1, guard=s)      # selected => cost >= b+1
        if k==0:
            for s in sel: F.add(s)
        else:
            if k<V:
                out=F.totalizer(sel,V-k); F.add(out[V-k-1])
    elif kind=="sum":
        d,S=a
        for v in (0,w): F.deg_eq(allv,v,d)
        P=[];M=[]
        for j in range(V):
            pair=(j,(j+1)%V); lab=[x for x in allv if x not in pair]
            p,m=F.terms(lab, w if 0 in pair else 0); P+=p; M+=m
        # sum_j a_j >= S  <=>  sum_j M4_j <= V*d - S
        K=V*d-S+1; ge=F.counter(P,M,K,K); F.require(ge(K),neg=True)
    return F,sel
if __name__=="__main__":
    kind=sys.argv[1]; V=int(sys.argv[2]); rest=sys.argv[3:]
    solver="g4"
    if rest and not rest[-1].lstrip("-").isdigit() and rest[-1]!="none": solver=rest.pop()
    args=[None if x=="none" else int(x) for x in rest]
    F,sel=build(kind,V,*args)
    if os.environ.get("CNF"): renc.write_cnf(F,os.environ["CNF"])
    r,t,mod=renc.solve(F,solver,proof=os.environ.get("PROOF"),want=bool(os.environ.get("MODEL")))
    if mod and os.environ.get("MODEL"): json.dump([[list(k),v] for k,v in mod.items()],open(os.environ["MODEL"],"w"))
    desc={"cut":lambda: f"V = {V} cuts <= {args[0]} degree >= {args[1]}",
          "cheap":lambda: f"V = {V} degree {args[0]} at most {args[1]} cheap pairs (views 0,{V//2})",
          "cheapall":lambda: f"V = {V} degree {args[0]} at most {args[1]} cheap pairs (degree at all vertices)",
          "sum":lambda: f"V = {V} degree {args[0]} sum >= {args[1]}"}[kind]()
    print(f"{desc}: {r} [{solver}, {t:.1f} s, {F.n} vars, {len(F.cl)} clauses]",flush=True)
