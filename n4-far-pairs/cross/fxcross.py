# fxcross.py (Fable 12-03): the "cross lemma" for two adjacent pairs P={y,x}, P'={z,w} whose windows (points within r=3) are disjoint
# and not adjacent.  Variables: brackets of the 16 window points.  Constraints: (R) on 5-sets of a point set WR, GP on a family of
# six-sets.  CROSS = sum over the 4 fans and the 4 twist states (partner in/out, other pair in/out) of the values of the slots
# (j,j+1) of a fan of one pair with j, j+1 in the window of the OTHER pair  (= 4 x the per-ordering average over the 8 pair-block
# orderings).  Claim: CROSS <= 40.   Modes:
#   mus seed            deletion-minimal GP family for "CROSS >= 41" UNSAT, then minimal (R) five-sets; writes JSON
#   cert fam.json out   CNF + DRUP proof (Glucose4) for the family in fam.json; checks the proof with a plain RUP checker
import sys, os, itertools, time, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rad import Enc
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
V=21; y,x,z,w=0,1,9,10; A=(y,x); B=(z,w)
winA=[(y+d)%V for d in range(-3,5)]; winB=[(z+d)%V for d in range(-3,5)]; W=sorted(winA+winB)
def build(fam, fives, T, selGP=False, selR=False):
    E=Enc(V); E.cl=[]; sel={}; selr={}
    for Q in fives:
        lits=[(-1)**i*E.var[tuple(q for q in Q if q!=Q[i])] for i in range(5)]
        if selR:
            v=E.new(); selr[Q]=v; E.cl.append(lits+[-v]); E.cl.append([-l for l in lits]+[-v])
        else: E.cl.append(lits); E.cl.append([-l for l in lits])
    for s in fam:
        n0=len(E.cl); E.gp(s)
        if selGP:
            v=E.new(); sel[s]=v
            for c in E.cl[n0:]: c.append(-v)
    lits=[]; nM=0
    for blk,other,ow in ((A,B,winB),(B,A,winA)):
        for u in blk:
            partner=[v for v in blk if v!=u][0]
            for N in ((),(partner,),other,tuple(sorted((partner,)+other))):
                P,M=E.fan(u,tuple(sorted(N)),1)
                for t,idx in enumerate(range(2,V-2)):
                    j,j1=(u+idx)%V,(u+idx+1)%V
                    if j in ow and j1 in ow: lits+=[P[t],-M[t]]; nM+=1
    cnf=CardEnc.atleast(lits=lits,bound=T+nM,top_id=E.n,encoding=EncType.totalizer); E.n=max(E.n,cnf.nv); E.cl+=cnf.clauses
    return E,sel,selr
mode=sys.argv[1]
if mode=='mus':
    seed=int(sys.argv[2]); rnd=random.Random(seed)
    fam=list(itertools.combinations(W,6)); fives=list(itertools.combinations(W,5))
    E,sel,selr=build(fam,fives,41,selGP=True,selR=True); S=Glucose4(bootstrap_with=E.cl)
    def minimise(cands, fixed, name):
        inv={v:k for k,v in cands.items()}
        assert not S.solve(assumptions=fixed+list(cands.values()))
        keep=[inv[l] for l in S.get_core() if l in inv]
        for _ in range(4):
            S.solve(assumptions=fixed+[cands[k] for k in keep]); k2=[inv[l] for l in S.get_core() if l in inv]
            if len(k2)>=len(keep): break
            keep=k2
        order=keep[:]; rnd.shuffle(order)
        for s in order:
            if s not in keep: continue
            trial=[k for k in keep if k!=s]
            if not S.solve(assumptions=fixed+[cands[k] for k in trial]):
                c2={inv[l] for l in S.get_core() if l in inv}; keep=[k for k in trial if k in c2]
        return keep
    t=time.time()
    print('without (R):', 'SAT' if S.solve(assumptions=list(sel.values())) else 'UNSAT', '| without GP:', 'SAT' if S.solve(assumptions=list(selr.values())) else 'UNSAT',flush=True)
    kf=minimise(sel,list(selr.values()),'gp'); kr=minimise(selr,[sel[k] for k in kf],'r'); kf=minimise({k:sel[k] for k in kf},[selr[k] for k in kr],'gp2')
    pts=sorted({p for s in kf for p in s}|{p for s in kr for p in s})
    out=dict(seed=seed,six=sorted(kf),five=sorted(kr),nsix=len(kf),nfive=len(kr),points=pts,sec=round(time.time()-t,1))
    json.dump(out,open(f'fable_logs/cross_mus_seed{seed}.json','w')); print({k:v for k,v in out.items() if k not in('six','five')},flush=True)
if mode=='cert':
    d=json.load(open(sys.argv[2])); out=sys.argv[3]
    E,_,_=build([tuple(s) for s in d['six']],[tuple(q) for q in d['five']],41)
    S=Glucose4(bootstrap_with=E.cl,with_proof=True); r=S.solve(); proof=S.get_proof() if not r else None
    print('instance:',E.n,'variables',len(E.cl),'clauses; solver says','SAT' if r else 'UNSAT',flush=True)
    with open(out+'.cnf','w') as f:
        f.write(f'p cnf {E.n} {len(E.cl)}\n'); f.writelines(' '.join(map(str,c))+' 0\n' for c in E.cl)
    open(out+'.drup','w').write('\n'.join(proof)+'\n')
    # plain RUP checker (unit propagation with watch-free counting; fine for small instances)
    clauses=[list(c) for c in E.cl]
    def rup(cls, lemma):
        val={}
        for l in lemma: val[-l]=True; val[l]=False
        changed=True
        while changed:
            changed=False
            for c in cls:
                unk=None; nunk=0; sat=False
                for l in c:
                    v=val.get(l)
                    if v is True: sat=True; break
                    if v is None: nunk+=1; unk=l
                if sat: continue
                if nunk==0: return True
                if nunk==1: val[unk]=True; val[-unk]=False; changed=True
        return False
    nl=0; ok=True; empty=False
    for line in proof:
        if line.startswith('d'): continue
        lem=[int(t) for t in line.split()[:-1]]; nl+=1
        if not rup(clauses,lem): ok=False; print('lemma fails RUP:',lem[:8]); break
        if not lem: empty=True; break
        clauses.append(lem)
    if ok and not empty: empty=rup(clauses,[])
    print(f'proof: {nl} lemmas checked by unit propagation, all RUP: {ok}, empty clause derived: {empty}',flush=True)
