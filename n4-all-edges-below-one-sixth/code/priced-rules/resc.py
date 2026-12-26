# cheapest rescue of a pattern for a real share table: RC2 with cached learned facts. W: dict (L,role)->weight (float); classes in HARD never broken
import sys,time,os,pickle,itertools,collections
from itertools import combinations
import gp,sat
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Solver
R=gp.ROLES
CACHE={}
HARD={(0,'TT'),(1,'vT')}
PR={(0,'TO'):10.0,(1,'TO'):1.0,(2,'vB'):3.0,(3,'BB'):1.0}
class RM(gp.PG):
    def prep(s,name):
        s.fn='cache/%s.pkl'%name; s.kn=[]
        if os.path.exists(s.fn): s.kn=pickle.load(open(s.fn,'rb'))
        s.R=Solver(name='glucose4',bootstrap_with=s.rclauses); s.idx=s.byN()
        s.n5=[s.L.V(('c',f)) for f in combinations(s.named,5)]
        # y clauses: keep for truth of breaks
        s.keyof={}
        for T in combinations(s.named,4):
            for sg in(1,-1): s.keyof[s.L.N(T,sg)]=(T,sg)
    def lit(s,T,sg,core): # core stored as (five,sign)
        return [-x for x in [e*s.L.V(('c',f)) for f,e in core]]+[s.L.N(T,sg)]
    def cheapest(s,W,scale=10**5,cap=None,tmax=300):
        L=s.L; w=WCNF(); t0=time.time()
        for c in s.C: w.append(c)
        for T,sg,core in s.kn: w.append(s.lit(T,sg,core))
        for y,(lev,role,T,B,_) in s.br.items():
            iw=int(round(W.get((lev,role),0)*scale))
            if iw: w.append([-y],weight=iw)
        r2=CapR(w,solver='g4',adapt=True,exhaust=True); r2.cap=None if cap is None else int(cap*scale)
        rv=s.nr; inv={v:k[1] for k,v in L.V.d.items() if k[0]=='c'}; ch=False
        try:
            while True:
                if time.time()-t0>tmax: return ('TIME',r2.cost/scale)
                m=r2.compute()
                if m is None: return ('CAP',r2.cost/scale) if r2.interrupted else ('NEVER',1e9)
                ms=set(m); val=lambda l:(l in ms) if l>0 else (-l not in ms)
                A=[x if val(x) else -x for x in s.n5]; new=0
                for (T,sg),cl in s.idx.items():
                    N=L.N(T,sg)
                    if val(N): continue
                    if all(any(val(l) for l in c if l!=-N) for c in cl): continue
                    tgt=sg*L.chi(*T,rv)
                    if s.R.solve(assumptions=A+[tgt]): continue
                    core=[x for x in s.R.get_core() or [] if x!=tgt]; i=0
                    while i<len(core):
                        c2=core[:i]+core[i+1:]
                        if s.R.solve(assumptions=c2+[tgt]): i+=1
                        else: k=set(s.R.get_core()); core=[x for x in c2 if x in k]
                    co=tuple((inv[abs(x)],1 if x>0 else -1) for x in core)
                    s.kn.append((T,sg,co)); ch=True; r2.add_clause(s.lit(T,sg,co)); new+=1
                    if new>=30: break
                if not new:
                    # real breaks: y forced, i.e. some clause with y otherwise unsatisfied
                    bs=set()
                    for c in s.C:
                        ys=[l for l in c if l in s.br]
                        if ys and val(ys[0]) and not any(val(l) for l in c if l!=ys[0]): bs.add(ys[0])
                    return ('OK',sum(W.get(s.br[y][:2],0) for y in bs),[s.br[y][:4] for y in bs])
        finally:
            r2.delete()
            if ch: pickle.dump(s.kn,open(s.fn,'wb'))
class CapR(RC2):
    cap=None
    def process_core(s):
        super().process_core()
        if s.cap is not None and s.cost>s.cap: s.interrupted=True
def get(P,levels,tag):
    key=(P.idx,tag)
    if key not in CACHE:
        if len(CACHE)>90: CACHE.clear()
        M=RM(P,{(0,'TO'):1,(1,'TO'):1,(2,'vB'):1,(3,'BB'):1},HARD); M.prep('%s_%s'%(P.name if hasattr(P,'name') else P.idx,tag)); CACHE[key]=M
    return CACHE[key]
def job(a):
    P,W,levels,cap,tmax=a
    t=time.time(); r=get(P,levels,'L'+''.join(map(str,levels))).cheapest(W,cap=cap,tmax=tmax); return P.idx,r,time.time()-t

def rhojob(a):
    P,W,tmax=a
    t=time.time(); r=get(P,(2,3),'n').cheapest(W,cap=11.0,tmax=tmax); return P.idx,99 if r[0]=='NEVER' else (int(round(r[1])) if r[0]=='OK' else -1),r[0],time.time()-t
