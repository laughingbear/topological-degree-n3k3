
# relation-level cores of the small lossy sets of ordering (y,x,z,w): how many (R)/GP relations does each need?
LOG=open('hp3review/logs/A11_small_cores.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
E2=rf.Ref(V); AUX2={t:E2.slot(*T3(t),full=True) for t in K1}; sel={}
for Q in itertools.combinations(W16,5): v=E2.new(); sel[('R',Q)]=v; E2.add_R(Q,sel=v)
for six in itertools.combinations(W16,6):
    for pr in itertools.combinations(six,2): v=E2.new(); sel[('GP',six,pr)]=v; E2.add(E2.GP_clauses(six,pr),sel=v)
CS=Solver(name='glucose4',bootstrap_with=E2.cl); inv={v:k for k,v in sel.items()}; top2=E2.nv+10
def core_of(labels,K,seeds=(0,1,2)):
    global top2
    L=[]
    for l in labels: p,m=AUX2[byl[l]]; L+=[p,-m]
    c=CardEnc.atleast(lits=L,bound=K+len(labels),top_id=top2,encoding=EncType.seqcounter); top2=max(top2,c.nv)+1; g=top2
    CS.append_formula([cl+[-g] for cl in c.clauses]); out=[]
    assert not CS.solve(assumptions=[g]+list(sel.values()))
    for seed in seeds:
        CS.solve(assumptions=[g]+list(sel.values())); keep=[inv[l] for l in CS.get_core() if l in inv]; random.Random(seed).shuffle(keep)
        for k in list(keep):
            if k not in keep: continue
            tr=[q for q in keep if q!=k]
            if not CS.solve(assumptions=[g]+[sel[q] for q in tr]): c2={inv[l] for l in CS.get_core() if l in inv}; keep=[q for q in tr if q in c2]
        assert all(CS.solve(assumptions=[g]+[sel[q] for q in keep if q!=k]) for k in keep)
        out.append(keep)
    return out
res={}
for labels,K in ((['y:10','w:19','w:20','w:0'],3),(['w:0','w:20','y:10'],2),(['y:9','z:0','z:20'],2),(['y:8','z:0','z:20'],2)):
    cores=core_of(labels,K); best=min(cores,key=len)
    P(f'set {labels}: "sum >= {K}" UNSAT; minimal relation cores (3 deletion orders, minimality verified): sizes {[len(c) for c in cores]}; smallest: {[(k[0],k[1])+((k[2],) if k[0]=="GP" else ()) for k in best]}')
    res[str(labels)]=[[list(map(str,k)) for k in c] for c in cores]
json.dump(res,open('hp3review/logs/A11_small_cores.json','w'))
