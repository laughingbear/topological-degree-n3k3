
# Route not tested by the author: at the CROSS level (sum over all four states) the pattern bound 44 is ADDITIVE over the 28 slot groups
# (12 touching groups <= 1, 16 other groups <= 2).  A set G of groups is "lossy" iff its groups cannot all be at their maxima under (R)+GP,
# and loss is monotone in G.  If lossy sets G_1..G_m and weights lam_i >= 0 with sum_{i: g in G_i} lam_i <= 1 for every group g have
# sum lam_i > 3, then every chirotope has total deficit >= 4, i.e. CROSS <= 40 (deficits are integers).  Enumerate minimal lossy sets (MARCO).
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
LOG=open('hp3review/logs/A10_cross_packing.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
GROUPS=sorted({(t[0],t[2]) for t in TERMS}); assert len(GROUPS)==28
def glab(g): return f"{NAME[g[0]]}:{g[1]}"
def gmax(g):
    u,j=g; other=(z,w) if u in (y,x) else (y,x); return 1 if (j in other or (j+1)%V in other) else 2
HS=Solver(name='glucose4',bootstrap_with=slot_cl+RGP_cl); top=TOP[0]+100000; A={}
for g in GROUPS:
    L=lits_of([t for t in TERMS if (t[0],t[2])==g]); c=CardEnc.atleast(lits=L,bound=gmax(g)+4,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)+1; A[g]=top
    HS.append_formula([cl+[-top] for cl in c.clauses])
INV={v:k for k,v in A.items()}
def sat(G): return HS.solve(assumptions=[A[g] for g in G])
assert sat([GROUPS[0]]) and not sat(GROUPS)
MAP=Solver(name='minisat22'); XV={g:i+1 for i,g in enumerate(GROUPS)}; MAP.set_phases([XV[g] for g in GROUPS])   # prefer large seeds
MUS=[]; MSS=[]; t0=time.time(); rnd=random.Random(7)
while time.time()-t0<600 and MAP.solve():
    m=set(MAP.get_model()); seed=[g for g in GROUPS if XV[g] in m]
    if sat(seed):
        mdl=set(HS.get_model()); cur=set(seed); rest=[g for g in GROUPS if g not in cur]; rnd.shuffle(rest)
        for g in rest:
            if sat(list(cur)+[g]): cur.add(g)
        MSS.append(frozenset(cur)); MAP.add_clause([XV[g] for g in GROUPS if g not in cur])
    else:
        keep=[INV[l] for l in HS.get_core()]; rnd.shuffle(keep)
        for k in list(keep):
            if k not in keep: continue
            tr=[q for q in keep if q!=k]
            if not sat(tr): c2={INV[l] for l in HS.get_core()}; keep=[q for q in tr if q in c2]
        MUS.append(frozenset(keep)); MAP.add_clause([-XV[g] for g in keep])
complete = not MAP.solve()
import collections
P(f'MARCO over 28 slot groups, hard constraints (R)+GP on the 16 points: {len(MUS)} minimal lossy sets, {len(MSS)} maximal lossless sets, enumeration complete: {complete} [{time.time()-t0:.0f}s]')
P('sizes of minimal lossy sets:',dict(sorted(collections.Counter(len(m) for m in MUS).items())))
P('sizes of maximal lossless sets:',dict(sorted(collections.Counter(len(m) for m in MSS).items())))
def hitting(muses, integer=False):
    Aeq=np.zeros((len(muses),28))
    for r,mu in enumerate(muses):
        for g in mu: Aeq[r,GROUPS.index(g)]=1
    if integer:
        res=milp(c=np.ones(28),constraints=LinearConstraint(Aeq,lb=np.ones(len(muses)),ub=np.inf),integrality=np.ones(28),bounds=Bounds(0,2)); return res.fun,res.x,None
    res=linprog(np.ones(28),A_ub=-Aeq,b_ub=-np.ones(len(muses)),bounds=[(0,None)]*28,method='highs'); return res.fun,res.x,-res.ineqlin.marginals
for kmax in sorted({len(m) for m in MUS}):
    sub=[m for m in MUS if len(m)<=kmax]; lp,xs,lam=hitting(sub); ip,_,_=hitting(sub,True)
    P(f'  lossy sets of size <= {kmax}: {len(sub)}; fractional packing / hitting LP value {lp:.4f}; integer hitting number {ip:.0f}   (need LP > 3 for CROSS <= 40)')
lp,xs,lam=hitting(MUS)
used=[(sorted(glab(g) for g in mu),round(float(l),4)) for mu,l in zip(MUS,lam) if l>1e-9]
P(f'all found sets: LP value {lp:.6f}; dual solution uses {len(used)} lossy sets, sizes {sorted(len(u[0]) for u in used)}')
json.dump(dict(complete=complete,mus=[sorted(glab(g) for g in m) for m in MUS],mss=[sorted(glab(g) for g in m) for m in MSS],lp=lp,dual=used),open('hp3review/logs/A10_cross_packing.json','w'))
for u_ in sorted(MUS,key=len)[:12]: P('   small lossy set:',sorted(glab(g) for g in u_))
