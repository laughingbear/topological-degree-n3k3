
# fxlocal3.py (as fxlocal2, plus weights: env WE = weight of slots inside the block's own window, WC = weight of the other inside slots)
# fxlocal2.py (Fable 12-03): local window bound for separated blocks; v2: fan states weighted by their number of orderings
# (divided by the gcd; 'norm' = #orderings/gcd), GP family 'all' (six-sets in W) or 'pairwise' (six-sets inside the windows of two blocks).
# usage: python3 fxlocal2.py V u0,u1,.. r T0 all|pairwise|none
# Points 0..V-1 on the cycle, U given; W = all points within distance r of a block. Constraints: (R) on 5-sets inside W, GP on
# six-sets inside W, nothing else. Objective: SUM over all block orderings (each block kept together, all internal orders) of the
# values of the INSIDE slots (slot (j,j+1) of the fan of u is inside iff u-1,u,u+1,j,j+1 all in W), fan side +1.
# Reports the largest T with "sum >= T" satisfiable (ascending search; last call UNSAT), and the implied bound
#   S <= (#outside edges, 1 per block-edge per ordering) + floor(T/#orderings)     [valid if every outside slot is plain]
# usage: python3 fxlocal.py V u0,u1,.. r T0 [nogp]
import sys, os, itertools, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rad import Enc
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
V=int(sys.argv[1]); U=tuple(int(x) for x in sys.argv[2].split(',')); r=int(sys.argv[3]); T0=int(sys.argv[4]); FAM=sys.argv[5]; WE=int(os.environ.get('WE','1')); WC=int(os.environ.get('WC','1'))
S_=set(U); BL=[]
for x in U:
    if (x-1)%V not in S_:
        B=[x]
        while (B[-1]+1)%V in S_: B.append((B[-1]+1)%V)
        BL.append(tuple(B))
W=sorted({(x+d)%V for x in U for d in range(-r,r+1)}); Ws=set(W)
E=Enc(V); E.cl=[]
for Q in itertools.combinations(W,5):
    lits=[(-1)**i*E.var[tuple(q for q in Q if q!=Q[i])] for i in range(5)]; E.cl.append(lits); E.cl.append([-l for l in lits])
win={B:{(x+d)%V for x in B for d in range(-r,r+1)} for B in BL}
if FAM=='all': fam=list(itertools.combinations(W,6))
elif FAM=='pairwise': fam=sorted({s for B1,B2 in itertools.combinations(BL,2) for s in itertools.combinations(sorted(win[B1]|win[B2]),6)})
else: fam=[]
for six in fam: E.gp(six)
orders=[]
for perm in itertools.permutations(BL):
    for inner in itertools.product(*[list(itertools.permutations(B)) for B in perm]): orders.append(tuple(x for B in inner for x in B))
import math, collections
mult=collections.Counter((u,tuple(sorted(o[:i]))) for o in orders for i,u in enumerate(o)); g=0
for v in mult.values(): g=math.gcd(g,v)
T={}; lits=[]; nM=0; n_in=0; n_out=0
for (u,N),mu in sorted(mult.items()):
    for rep in range(mu//g):
        if (u,N) not in T: T[(u,N)]=E.fan(u,N,1)
        P,M=T[(u,N)]
        for t,idx in enumerate(range(2,V-2)):
            j,j1=(u+idx)%V,(u+idx+1)%V
            if {(u-1)%V,u,(u+1)%V,j,j1}<=Ws:
                myB=[B for B in BL if u in B][0]; wgt=WE if {j,j1}<=win[myB] else WC
                for _ in range(wgt): lits+= [P[t],-M[t]]; nM+=1
                n_in+=1
            else: n_out+=1
# outside edges per block (pairs: edges j=y+2..y-2 minus inside ones), counted per ordering
out_edges=0
for B in BL:
    y=B[0]; x=B[-1]
    edges=[(y+k)%V for k in range(2,V-1)] if len(B)==2 else [(y+k)%V for k in range(2,V-2)]
    ins=[j for j in edges if any({(u-1)%V,u,(u+1)%V,j,(j+1)%V}<=Ws for u in B if j not in ((u-2)%V,(u-1)%V,u,(u+1)%V))]
    out_edges+=len(edges)-len(ins)
tot=ITotalizer(lits=[-l for l in lits],ubound=max(1,nM-T0+1),top_id=E.n)
Sv=Cadical153(bootstrap_with=E.cl+tot.cnf.clauses)
print(json.dumps(dict(V=V,U=U,r=r,W=W,norders=len(orders),inside_slot_terms=n_in,outside_slot_terms=n_out,out_edges=out_edges,gp=FAM,nsix=len(fam),norm=len(orders)//g)),flush=True)
def sat(K):
    j=nM-K; t=time.time()
    res=Sv.solve(assumptions=[-tot.rhs[j]]) if 0<=j<len(tot.rhs) else (False if j<0 else None)
    val=None
    if res:
        m=set(Sv.get_model()); val=sum(1 for l in lits if l in m)-nM
    print(json.dumps(dict(T=K,result='SAT' if res else 'UNSAT',value=val,sec=round(time.time()-t,1))),flush=True); return val
if len(sys.argv)>6:      # descending list of thresholds: stop at the first SAT
    best=None
    for K in [int(x) for x in sys.argv[6].split(',')]:
        v=sat(K)
        if v is not None: best=v; break
    print(json.dumps(dict(mode='descending',first_sat=best,norm=len(orders)//g,out_edges=out_edges)),flush=True); sys.exit()
K=T0; best=None
while True:
    v=sat(K)
    if v is None: break
    best=v; K=v+1
if best is not None:
    print(json.dumps(dict(Tmax=best,bound_S=out_edges+best//(len(orders)//g),norm=len(orders)//g)),flush=True)
