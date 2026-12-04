
LOG=open('hp3review/logs/A5b_A6_A7.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
# --- A5 sharpened: is y:8 needed?  four slots y:10, w:19, w:20, w:0 on seven points, one GP relation
FOUR=FIVE[1:]
def inst_terms(terms,K,rel):
    E=rf.Ref(V); L,n=E.count_lits(terms,full=True)
    if rel=='one': E.add(E.GP_clauses((0,1,9,10,11,20),(0,10)))
    return E.cl+CardEnc.atleast(lits=L,bound=K+n,top_id=E.nv,encoding=EncType.seqcounter).clauses
for rel in ('none','one'):
    for K in (2,3):
        res={}
        for name in ('cadical195','glucose4','minisat22'):
            with Solver(name=name,bootstrap_with=inst_terms(FOUR,K,rel)) as s: res[name]='SAT' if s.solve() else 'UNSAT'
        P(f'A5 four slots y:10,w:19,w:20,w:0 (states of ordering yxzw): sum >= {K}, relations={rel}:',res)
# hand lemma checked exhaustively at pattern level: y:10 = w:19 = w:0 = +1 and the relation => w:20 = -1
E=rf.Ref(V); cl=[]
for t in (FIVE[1],FIVE[2],FIVE[4]): p,m=E.slot(*t,full=True); cl.append([p])
p4,m4=E.slot(*FIVE[3],full=True); E.add(E.GP_clauses((0,1,9,10,11,20),(0,10)))
with Solver(name='cadical195',bootstrap_with=E.cl+cl+[[-m4]]) as s: P('y:10=w:19=w:0=+1, relation, and w:20 != -1 :', 'SAT' if s.solve() else 'UNSAT (so w:20 = -1 is forced)')
with Solver(name='cadical195',bootstrap_with=E.cl+cl) as s: P('y:10=w:19=w:0=+1 with the relation (w:20 free):', 'SAT' if s.solve() else 'UNSAT')
# --- A6: smallest lossy set in ordering (y,x,z,w)
K1=ord_terms((y,x,z,w)); byl={lab(t):t for t in K1}
def mx(terms,mode,hi):
    b=None
    for K in range(hi,-len(terms)-1,-1):
        if ask(terms,K,mode): b=K; break
    return b
S3=[byl[k] for k in ('y:9','z:0','z:20')]
for name in ('cadical195','glucose4','minisat22'):
    P('A6 set y:9,z:0,z:20 :',name,'pattern >=2',ask(S3,2,'pat',solver=name),'pattern >=3',ask(S3,3,'pat',solver=name),'| R+GP >=1',ask(S3,1,'RGP',solver=name),'R+GP >=2',ask(S3,2,'RGP',solver=name))
# are there lossy sets of size 1 or 2 in this ordering?  (all 28 singles, all 378 pairs)
t0=time.time(); small_lossy=[]
for r_ in (1,2):
    for c in itertools.combinations(K1,r_):
        pm=mx(list(c),'pat',r_)
        if ask(list(c),pm,'RGP')==False: small_lossy.append([lab(t) for t in c])
P('lossy sets of size 1 or 2 (pattern max not reached with R+GP):',small_lossy,f'[{time.time()-t0:.0f}s]')
t0=time.time(); l3=[]
for c in itertools.combinations(K1,3):
    pm=mx(list(c),'pat',3)
    if not ask(list(c),pm,'RGP'): l3.append((sorted(lab(t) for t in c),pm))
P('lossy sets of size 3:',len(l3),'of',3276,f'[{time.time()-t0:.0f}s]'); 
for s_ in l3: P('   ',s_)
json.dump(dict(size12=small_lossy,size3=l3),open('hp3review/logs/A6_small_lossy.json','w'))
