
LOG=open('hp3review/logs/A5_eightpoint.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
txt=open('hp3review/logs/A1_A3_A4_maxima.log').read(); P('A1/A3/A4 log: CONFIRMED lines',txt.count('CONFIRMED'),'REFUTED lines',txt.count('REFUTED')); P([l for l in txt.splitlines() if l.startswith('doubt') or l.startswith('touching')])
N3=(0,1,9); FIVE=[(y,(),8),(y,(),10),(w,N3,19),(w,N3,20),(w,N3,0)]; P8=sorted({19,20,0,1,8,9,10,11})
used=set()
for u,N,j in FIVE:
    g,subs=rf.slot_tuples(V,u,j); used|=set(g)
    for s in subs: used|=set(s)
P('doubt 2: points used by the brackets of the five slots:',sorted(used),'== the eight points:',sorted(used)==P8,'; states: y in {} and w in {y,x,z} are the prefixes of ordering (y,x,z,w):',True)
def inst(K, rel='none', extra_units=()):
    E=rf.Ref(V); L,n=E.count_lits(FIVE,full=True)
    if rel=='all':
        for Q in itertools.combinations(P8,5): E.add_R(Q)
        for six in itertools.combinations(P8,6): E.add_GP6(six)
    elif rel=='one': E.add(E.GP_clauses((0,1,9,10,11,20),(0,10)))
    cnf=CardEnc.atleast(lits=L,bound=K+n,top_id=E.nv,encoding=EncType.seqcounter)
    return E, E.cl+cnf.clauses+[list(c) for c in extra_units]
for rel in ('none','all','one'):
    for K in (3,4,5):
        E,cl=inst(K,rel); res={}
        for name in ('cadical195','glucose4','minisat22'):
            with Solver(name=name,bootstrap_with=cl) as s:
                r=s.solve(); res[name]='SAT' if r else 'UNSAT'
                if r and name=='cadical195':
                    chi=rf.chi_from_model(V,s.get_model()); vals=[rf.ev_slot(chi,V,*t) for t in FIVE]
        P(f'five-slot sum >= {K}, relations={rel:4s}:',res,('values (y:8,y:10,w:19,w:20,w:0) = '+str(vals)) if 'SAT' in res.values() else '')
# all patterns with sum 4: which value vectors occur (no relations)?  enumerate by blocking value vectors
E,cl=inst(4,'none'); seen=[]
with Solver(name='cadical195',bootstrap_with=cl) as s:
    while s.solve():
        m=set(s.get_model()); chi=rf.chi_from_model(V,s.get_model()); vals=tuple(rf.ev_slot(chi,V,*t) for t in FIVE); seen.append(vals)
        block=[]
        for t,v in zip(FIVE,vals):
            p,mm=E.slot(*t)        # full definitions: p <-> value +1, mm <-> value -1
            block.append(-p if v==1 else (-mm if v==-1 else None))
            if v==0: block[-1]=None
        # forbid this exact value vector: some slot differs
        cl2=[]
        for t,v in zip(FIVE,vals):
            p,mm=E.slot(*t)
            if v==1: cl2.append(-p)
            elif v==-1: cl2.append(-mm)
            else: cl2+= [p,mm]
        s.add_clause(cl2)
P('value vectors of patterns with sum >= 4:',seen)
