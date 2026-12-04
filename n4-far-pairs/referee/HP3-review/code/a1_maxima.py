
LOG=open('hp3review/logs/A1_A3_A4_maxima.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
UNSAT_SOLVERS=('cadical195','glucose4','minisat22')
def confirm(label,terms,claim_rgp,claim_pat,check_viol=False):
    """claimed maxima: SAT at claim (model re-evaluated without solver), UNSAT at claim+1 with three solvers"""
    out={}
    for mode,claim in (('RGP',claim_rgp),('pat',claim_pat)):
        t=time.time(); r,mdl=ask(terms,claim,mode,want_model=True); ok=bool(r); evs=None; viol=None
        if r:
            chi=rf.chi_from_model(V,mdl); evs=ev_sum(chi,terms); ok = ok and evs>=claim
            if mode=='RGP' and check_viol: viol=rf.violations(chi,W16); ok = ok and viol==(0,0)
        uns={s:(not ask(terms,claim+1,mode,solver=s)) for s in UNSAT_SOLVERS}
        # if pattern UNSAT at claim+1 already covers RGP when claims are equal, we still ran RGP itself
        out[mode]=dict(claim=claim,sat_at_claim=bool(r),evaluated_sum=evs,viol=viol,unsat_at_claim_plus_1=uns,sec=round(time.time()-t,1))
        ok = ok and all(uns.values())
        P(f'{label:38s} {mode:3s} max={claim:3d}  SAT@{claim}:{bool(r)} eval={evs} viol(R,GP)={viol}  UNSAT@{claim+1}:{uns}  -> {"CONFIRMED" if ok else "REFUTED"}  [{out[mode]["sec"]}s]')
    return out
RES={}
fans=(y,x,z,w)
P('=== A1: CROSS and sub-sums over all four states (112 terms) ===')
RES['all']=confirm('all four fans (CROSS)',TERMS,40,44,check_viol=True)
for r_ in (1,2,3):
    for comb in itertools.combinations(fans,r_):
        RES[str(comb)]=confirm('fans '+''.join(NAME[u] for u in comb),[t for t in TERMS if t[0] in comb],11*r_,11*r_)
def touching(t):
    u,sn,j=t; other=(z,w) if u in (y,x) else (y,x); return j in other or (j+1)%V in other
kt=[t for t in TERMS if touching(t)]; kp=[t for t in TERMS if not touching(t)]
P('touching slot groups',len({(t[0],t[2]) for t in kt}),'other groups',len({(t[0],t[2]) for t in kp}))
RES['touching']=confirm('12 groups touching the other pair',kt,12,12); RES['plain']=confirm('16 other groups',kp,32,32)
P('=== A3: per pair-block ordering (28 terms each) ===')
ORDS=rf.block_orderings([(y,x),(z,w)])
def ord_terms(o):
    st={o[0]:'0',o[1]:'p',o[2]:'o',o[3]:'po'}
    # check that these labels are the actual prefix sets of the ordering
    for i,u in enumerate(o): assert states(u)[st[u]]==tuple(sorted(o[:i]))
    return [t for t in TERMS if t[1]==st[t[0]]]
cover={t:0 for t in TERMS}
for o in ORDS:
    for t in ord_terms(o): cover[t]+=1
P('doubt 1: number of the 8 orderings in which each of the 112 (fan,state,slot) terms occurs:',sorted(set(cover.values())))
for o in ORDS: RES['ord'+str(o)]=confirm('ordering '+str(o),ord_terms(o),10,12,check_viol=True)
P('=== A4: ordering (y,x,z,w), fan subsets ===')
K1=ord_terms((y,x,z,w))
claims={1:{c:(4,4) for c in itertools.combinations(fans,1)},2:{c:(7,7) for c in itertools.combinations(fans,2)},
        3:{(y,x,z):(9,9),(y,x,w):(10,10),(y,z,w):(9,10),(x,z,w):(9,9)}}
for r_ in (1,2,3):
    for comb,(a,b) in claims[r_].items():
        RES['A4'+str(comb)]=confirm('ord(yxzw) fans '+''.join(NAME[u] for u in comb),[t for t in K1 if t[0] in comb],a,b)
json.dump(RES,open('hp3review/logs/A1_A3_A4_maxima.json','w'),default=str)
