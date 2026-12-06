# DRUP certificates for the two L* gadgets (pattern level): SA: OBJ >= 37 UNSAT; SS: OBJ >= 25 UNSAT (V = 21, z = 0, P = (9,10) / z' = 10).
# Also the matching SAT witnesses at 36 / 24. Proofs checked with a plain forward RUP checker (as fxcross.py of addendum 12).
import sys, itertools
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
import hyb
from xmix import Enc, win
def inst(kind):
    V=21; E=Enc(V); lits=[]; const=0
    if kind=='SA':
        z,P=0,(9,10); Wz=win((z,),V); WP=win(P,V)
        for zfirst in (True,False):
            Nz=() if zfirst else tuple(sorted(P)); NP=(z,) if zfirst else ()
            l,c=hyb.single_row(E,z,WP,Nz,2); lits+=l; const+=c
            l,c=hyb.pair_rows(E,P,Wz,NP,2); lits+=l; const+=c
        need=36
    else:
        z,z2=0,10; W1=win((z,),V); W2=win((z2,),V)
        for zfirst in (True,False):
            N1=() if zfirst else (z2,); N2=(z,) if zfirst else ()
            for u,ow,N in ((z,W2,N1),(z2,W1,N2)):
                l,c=hyb.single_row(E,u,ow,N,2); lits+=l; const+=c
        need=24
    return E,lits,const,need
def rup_check(clauses, proof):
    clauses=[list(c) for c in clauses]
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
    n=0
    for line in proof:
        if line.startswith('d'): continue
        lem=[int(t) for t in line.split()[:-1]]; n+=1
        if not rup(clauses,lem): return False,n,False
        if not lem: return True,n,True
        clauses.append(lem)
    return True,n,rup(clauses,[])
for kind in ('SA','SS'):
    E,lits,const,need=inst(kind)
    for K,expect in ((need+1,'UNSAT'),(need,'SAT')):
        cnf=CardEnc.atleast(lits=lits,bound=K-const,top_id=E.n,encoding=EncType.totalizer); cl=E.cl+cnf.clauses; nv=max(E.n,cnf.nv)
        S=Glucose4(bootstrap_with=cl,with_proof=(expect=='UNSAT')); r=S.solve()
        print(f'{kind}: OBJ >= {K}: {"SAT" if r else "UNSAT"} (expected {expect}); {nv} vars, {len(cl)} clauses',flush=True)
        if not r:
            pr=S.get_proof(); fn=f'cert_{kind}_ge{K}'
            open(fn+'.cnf','w').write(f'p cnf {nv} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl)); open(fn+'.drup','w').write('\n'.join(pr)+'\n')
            ok,n,empty=rup_check(cl,pr); print(f'   proof {fn}.drup: {n} lemmas, all RUP: {ok}, empty clause: {empty}',flush=True)
        S.delete()
