
# Part A setup: cross instance V=21, (y,x,z,w)=(0,1,9,10), windows A, B; persistent solvers with selector-guarded cardinalities
import sys, itertools, json, time, random
sys.path.insert(0,'hp3review/code'); import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
V=21; y,x,z,w=0,1,9,10
winA=[(y+d)%V for d in range(-3,5)]; winB=[(z+d)%V for d in range(-3,5)]; W16=sorted(winA+winB)
NAME={y:'y',x:'x',z:'z',w:'w'}
def states(u):
    blk,other=((y,x),(z,w)) if u in (y,x) else ((z,w),(y,x)); p=[v for v in blk if v!=u][0]
    return {'0':(), 'p':(p,), 'o':tuple(sorted(other)), 'po':tuple(sorted((p,)+other))}
def cross_slots(u):
    ow=winB if u in (y,x) else winA
    return [j for j in rf.fan_slots(V,u) if j in ow and (j+1)%V in ow]
TERMS=[(u,sn,j) for u in (y,x,z,w) for sn in ('0','p','o','po') for j in cross_slots(u)]
assert len(TERMS)==112 and all(len(cross_slots(u))==7 for u in (y,x,z,w))
def T3(t): u,sn,j=t; return (u,states(u)[sn],j)
E=rf.Ref(V); AUX={t:E.slot(*T3(t),full=True) for t in TERMS}; slot_cl=list(E.cl); E.cl=[]
t0=time.time()
for Q in itertools.combinations(W16,5): E.add_R(Q)
for six in itertools.combinations(W16,6): E.add_GP6(six)
RGP_cl=E.cl; E.cl=[]
print('base clauses: slots',len(slot_cl),'(R)+GP',len(RGP_cl),'build',round(time.time()-t0,1),'s',flush=True)
SOLVERS={}
def get(solver,mode):
    k=(solver,mode)
    if k not in SOLVERS:
        SOLVERS[k]=Solver(name=solver,bootstrap_with=slot_cl+(RGP_cl if mode=='RGP' else []))
    return SOLVERS[k]
TOP=[E.nv]
def lits_of(terms):
    L=[]
    for t in terms: p,m=AUX[t]; L+=[p,-m]
    return L
def ask(terms,K,mode,solver='cadical195',extra=(),want_model=False):
    """is sum(values of terms) >= K satisfiable? mode 'RGP' or 'pat'. extra: list of (terms, 'le', bound) side constraints"""
    S=get(solver,mode); L=lits_of(terms); n=len(terms); sel=[]
    if K+n>len(L): return (False,None) if want_model else False
    def guarded(cnf):
        TOP[0]=max(TOP[0],cnf.nv)+1; s=TOP[0]; S.append_formula([c+[-s] for c in cnf.clauses]); sel.append(s)
    if K+n>0: guarded(CardEnc.atleast(lits=L,bound=K+n,top_id=TOP[0],encoding=EncType.seqcounter))
    for tt,kind,b in extra:
        L2=lits_of(tt); guarded(CardEnc.atmost(lits=L2,bound=b+len(tt),top_id=TOP[0],encoding=EncType.seqcounter))
    r=S.solve(assumptions=sel); mdl=S.get_model() if (r and want_model) else None
    for s in sel: S.add_clause([-s])
    return (r,mdl) if want_model else r
def ev_sum(chi,terms): return sum(rf.ev_slot(chi,V,*T3(t)) for t in terms)
def lab(t): return f"{NAME[t[0]]}:{t[-1]}"
