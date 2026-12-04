
# A hand-proof route the author did not test: a FRACTIONAL combination of small lemmas.
# Variables v_t in [-1,1] for the 28 cross terms of ordering (y,x,z,w). Valid inequalities: sum_{t in S} v_t <= b_S, b_S = exact (R)+GP maximum
# of the slot set S (solver). If the LP maximum of sum_t v_t under the inequalities with |S| <= k is < 11, then "sum <= 10" follows from
# lemmas on at most k slots each (integrality), with the LP dual as the list of weights.
import numpy as np, scipy
from scipy.optimize import linprog
LOG=open('hp3review/logs/A9_lp_route.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
IDX={l:i for i,l in enumerate(G1)}
pcache={}
def pmax(S):
    k=frozenset(S)
    if k not in pcache: T=terms_of(sorted(k)); pcache[k]=mx(T,'pat',len(T))
    return pcache[k]
def rmax(S): return mxs(S)[0]
INEQ={}                                     # frozenset(labels) -> rhs
t0=time.time()
for r_ in (1,2,3):
    for c in itertools.combinations(G1,r_):
        k=frozenset(c); pm=pmax(k); INEQ[k]=pm
for s in l3: INEQ[s]=rmax(s)
P(f'inequalities with |S| <= 3: {len(INEQ)} (pattern maxima; the three lossy 3-sets with their (R)+GP maxima {[ (sorted(s),INEQ[s]) for s in l3]}) [{time.time()-t0:.0f}s]')
def solve_lp(ineq):
    keys=list(ineq); A=np.zeros((len(keys),28)); b=np.zeros(len(keys))
    for r,k in enumerate(keys):
        for l in k: A[r,IDX[l]]=1
        b[r]=ineq[k]
    res=linprog(-np.ones(28),A_ub=A,b_ub=b,bounds=[(-1,1)]*28,method='highs'); assert res.status==0
    return -res.fun,res.x,keys,res.ineqlin.marginals
PAT={k:pmax(k) for k in INEQ}
vp,_,_,_=solve_lp(PAT); val,vstar,keys,dual=solve_lp(INEQ)
P(f'LP bound from |S| <= 3: pattern-level inequalities only: {vp:.4f}; with the three lossy 3-set lemmas: {val:.4f}  (need < 11)')
hist=[(3,len(INEQ),val)]
import numpy as np
for size in (4,5,6):
    combos=list(itertools.combinations(range(28),size)); M=np.array(combos); rounds=0
    while time.time()-t0<1500:
        rounds+=1; sums=vstar[M].sum(axis=1); order=np.argsort(-sums); added=0; tested=0
        for ci in order[:4000]:
            S=frozenset(G1[i] for i in combos[ci])
            if S in INEQ: continue
            sv=sums[ci]; pm=pmax(S)
            if sv>pm+1e-7: INEQ[S]=pm; added+=1; continue
            if sv>pm-1+1e-7 and tested<250:            # could be violated if the set is lossy
                tested+=1; rm=rmax(S)
                if rm<pm:
                    if sv>rm+1e-7: INEQ[S]=rm; added+=1
            if added>=60: break
        val,vstar,keys,dual=solve_lp(INEQ); hist.append((size,len(INEQ),val))
        P(f'  size {size} round {rounds}: +{added} inequalities (R+GP maxima computed for {tested} sets) -> LP bound {val:.4f} [{time.time()-t0:.0f}s]')
        if added==0 or val<11-1e-6: break
    if val<11-1e-6: break
P('LP history (max size, #inequalities, bound):',[(a,b_,round(c,4)) for a,b_,c in hist])
act=[(sorted(k),INEQ[k],round(-d,4)) for k,d in zip(keys,dual) if abs(d)>1e-9]
lossy_act=[a for a in act if pcache.get(frozenset(a[0]),None) is not None and pcache[frozenset(a[0])]>a[1]]
P(f'final LP bound {val:.4f}; active inequalities {len(act)}, of which lossy (need (R)+GP) {len(lossy_act)}; sizes of lossy active sets {sorted(len(a[0]) for a in lossy_act)}')
json.dump(dict(bound=val,active=act,lossy_active=lossy_act,history=hist,ineq=[(sorted(k),v) for k,v in INEQ.items() if len(k)>3 or k in l3]),open('hp3review/logs/A9_lp_route.json','w'))
