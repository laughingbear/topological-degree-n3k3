# least largest damage at one node that rescues a pattern. Shares: WT[(L,role)] integers (units); classes not in WT cost nothing; HARD classes may not be broken
import sys,time,itertools
from itertools import combinations
import sat
from sat import psign
from pysat.card import CardEnc,EncType,ITotalizer
from pysat.solvers import Solver
ONLYOWN=True
ROLES=['vB','vT','BB','BT','TT','vO','BO','TO']
def nm(a,d): return a+d if a+d in ROLES else d+a
def forced(C,tets,links):
    """tetrahedra that lie in every connected set of tetrahedra containing all corners C (|C|>=4)"""
    n=len(tets); full=[i for i in range(n) if C<=set(tets[i])]
    if full: return full if len(C)>=4 else None
    # leaves pruning: a node is forced iff removing it leaves no component containing all of C
    out=[]
    for x in range(n):
        seen={x}; ok=True
        for s in range(n):
            if s in seen: continue
            comp=[s]; seen.add(s)
            for a in comp:
                for b in links[a]:
                    if b not in seen: seen.add(b); comp.append(b)
            if C<=set().union(*[set(tets[i]) for i in comp]): ok=False
        if ok: out.append(x)
    return out
class PG(sat.Model):
    def __init__(s,P,WT,hard,full=True):
        s.WT=WT; s.hardcl=hard; s.cl=[]; s.br={}
        s.tets=[tuple(x+2 for x in t) for t in P.tets]; n=len(s.tets)
        s.links=[[j for j in range(n) if j!=i and len(set(s.tets[i])&set(s.tets[j]))==3] for i in range(n)]
        s.fc={}
        super().__init__(P,False,full)
    def loc(s,C):
        if C not in s.fc: s.fc[C]=forced(set(C),s.tets,s.links)
        return s.fc[C]
    def center(s,f,C):
        """canonical node(s): forced nodes with most corners of C"""
        m=max(len(set(s.tets[i])&set(C)) for i in f); return [i for i in f if len(set(s.tets[i])&set(C))==m]
    def rules(self,T,sg):
        L=self.L; nam=self.named; out=[]
        N=L.N(T,sg); oth=[v for v in nam if v not in T]; b={v:sg*L.chi(*T,v) for v in oth}
        tp,tq=0 in T,1 in T
        if (tp or tq) and not(tp and tq and T not in self.free4):
            c0=[-N]+[b[v] for v in oth]+[sg*L.s(*T)]
            if tp and tq:
                if (0,'TT') in self.hardcl: out.append(c0)
            elif (0,'TO') in self.hardcl: out.append(c0)
            elif self.WT.get((0,'TO'),0):
                y=L.V(('y',T,sg,())); self.br[y]=(0,'TO',T,(),self.WT[(0,'TO')]); out.append(c0+[y])
        lm=max([l for l,_ in self.WT]+[l for l,_ in self.hardcl])
        for v in oth:
            Fs=[tuple(y for y in T+(v,) if y!=x) for x in T]
            cc=[sg*psign(tuple(Fx)+(x,))*psign(tuple(T)+(v,)) for x,Fx in zip(T,Fs)]
            mu=[-sg*L.s(*T)]+[-c*L.s(*Fx) for c,Fx in zip(cc,Fs)]
            ro=[x for x in oth if x!=v]
            for r in range(min(len(ro),lm-1)+1):
                for X in combinations(ro,r):
                    B=(v,)+X; lev=len(B)
                    role=lambda x:'T' if x in T else 'v' if x==v else 'B' if x in B else 'O'
                    a,d=role(0),role(1)
                    if a=='O' and d=='O': continue
                    R=nm(a,d); cond=[-N,-b[v]]+[-b[x] for x in X]+[b[x] for x in ro if x not in X]
                    hd=(lev,R) in self.hardcl; w=self.WT.get((lev,R),0)
                    if not hd and not w: continue
                    if not hd:
                        y=L.V(('y',T,sg,B)); self.br[y]=(lev,R,T,B,w); cond=cond+[y]
                    for e in itertools.product((1,-1),repeat=5):
                        pr=e[0]*e[1]*e[2]*e[3]*e[4]
                        if pr>0 and not(lev==1 and not(e.count(1)==5 or (e.count(1)==1 and e[0]==-1))): continue
                        out.append(cond+[-z*m for z,m in zip(e,mu)])
        return out
    def bound(self,t,den=1):
        """at every node the damage is < t (units); damage of a break split evenly over its canonical nodes, times den"""
        per={i:[] for i in range(len(self.tets))}
        for y,(lev,R,T,B,w) in self.br.items():
            C=frozenset(x for x in T+B if x>1); f=self.center(self.loc(C),C)
            assert den*w%len(f)==0,(den,w,len(f))
            for i in f: per[i]+=[y]*(den*w//len(f))
        top=self.L.V.n+1
        self.extra=[]
        for i,l in per.items():
            if len(l)<t*den: continue
            enc=CardEnc.atmost(lits=l,bound=t*den-1,top_id=top,encoding=EncType.kmtotalizer) if len(set(l))==len(l) else self.pb(l,t*den-1,top)
            self.extra+=enc.clauses; top=max(top,enc.nv)
        self.C=self.C+self.extra; self.L.V.n=top+1
    def pb(self,l,bd,top):
        # repeated literals: copy variables
        import collections
        c=collections.Counter(l); lits=[]; cl=[]
        for y,n in c.items():
            lits.append(y)
            for _ in range(n-1): top+=1; cl.append([-y,top]); lits.append(top)
        enc=CardEnc.atmost(lits=lits,bound=bd,top_id=top,encoding=EncType.kmtotalizer); enc.clauses.extend(cl); enc.nv=max(enc.nv,top); return enc
    def run(self,tmax=600):
        t0=time.time(); L=self.L
        named5=[L.V(('c',f)) for f in combinations(self.named,5)]
        self.learned=[]; M=Solver(name='cadical153',bootstrap_with=self.C); R=Solver(name='glucose4',bootstrap_with=self.rclauses); rv=self.nr; self.rounds=0
        # facts matter if N false and some rule with N true is broken: rules rebuilt from clause list
        ru={}
        for c in self.C:
            pass
        idx=self.byN()
        try:
            while True:
                self.rounds+=1
                if time.time()-t0>tmax: return 'TIME'
                if not M.solve(): return 'IMPOSSIBLE'
                m=M.get_model(); val=lambda l:(m[abs(l)-1]>0)==(l>0) if abs(l)<=len(m) else l<0
                A=[x if val(x) else -x for x in named5]; new=0
                for (T,sg),cl in idx.items():
                    N=L.N(T,sg)
                    if val(N): continue
                    if all(any(val(l) for l in c if l!=-N) for c in cl): continue
                    tgt=sg*L.chi(*T,rv)
                    if R.solve(assumptions=A+[tgt]): continue
                    core=[x for x in R.get_core() or [] if x!=tgt]; i=0
                    while i<len(core):
                        c2=core[:i]+core[i+1:]
                        if R.solve(assumptions=c2+[tgt]): i+=1
                        else: k=set(R.get_core()); core=[x for x in c2 if x in k]
                    self.learned.append((T,sg,core)); M.add_clause([-x for x in core]+[N]); new+=1
                    if new>=30: break
                if not new: self.model=m; self.val=val; return 'POSSIBLE'
        finally: M.delete(); R.delete(); self.time=time.time()-t0
    def byN(self):
        L=self.L; rev={}
        for T in combinations(self.named,4):
            for sg in(1,-1): rev[L.N(T,sg)]=(T,sg)
        out={}
        for c in self.C:
            for l in c:
                if -l in rev: out.setdefault(rev[-l],[]).append(c)
        return out
def level(P,WT,hard,tmaxv=8,den=2,tmax=200):
    """largest t (units) with: impossible when every node has damage < t"""
    g=0
    for t in range(1,tmaxv+1):
        M=PG(P,WT,hard); M.bound(t,den); r=M.run(tmax)
        if r!='IMPOSSIBLE': return g,r
        g=t
    return g,'cap'
H12={(1,r) for r in ROLES}|{(2,r) for r in ROLES}
W3={(3,r):1 for r in ROLES}
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    from functools import partial
    PS=sat.read('patterns.pat'); sel=[p for p in PS if p.n<=int(sys.argv[1])]
    with ProcessPoolExecutor(2) as ex:
        for p,(g,r) in zip(sel,ex.map(partial(level,WT=W3,hard=H12),sel)): print(p.idx,p.n,len(p.tets),'g',g,r,flush=True)
