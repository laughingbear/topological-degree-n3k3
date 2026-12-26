# B220 step 2: own test whether a pattern is impossible (sign model with learned facts "nobody else beyond T").
# points: 0=p, 1=q, 2..n+1 = named ring corners in circular order, then (parity only) g; in the second model one more corner r.
import sys,itertools,time,os
from itertools import combinations
from pysat.solvers import Solver
def psign(t):
    s=1
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]>t[j]: s=-s
    return s
class Vars:
    def __init__(self): self.n=0; self.d={}
    def __call__(self,k):
        v=self.d.get(k)
        if v is None: self.n+=1; v=self.d[k]=self.n
        return v
def tpl(t):
    return tuple(sorted(t)),psign(t)
class Lits:
    def __init__(self): self.V=Vars()
    def chi(self,*t): k,s=tpl(t); return s*self.V(('c',k))
    def s(self,*t): k,s=tpl(t); return s*self.V(('s',k))
    def N(self,T,sg): return self.V(('N',tuple(sorted(T)),sg))
def gp(lit,pts,rank,must=None):
    """three-term relations; must: only those that contain this point"""
    out=[]
    for A in combinations(pts,rank-2):
        rest=[x for x in pts if x not in A]
        for q4 in combinations(rest,4):
            if must is not None and must not in A and must not in q4: continue
            a,b,c,d=q4
            P=[(lit(*A,a,b),lit(*A,c,d)),(-lit(*A,a,c),lit(*A,b,d)),(lit(*A,a,d),lit(*A,b,c))]
            for sg in (1,-1):       # forbid: all three products = sg
                for e in itertools.product((1,-1),repeat=3):
                    cl=[]
                    for (x,y),z in zip(P,e): cl+= [-z*x,-z*sg*y]
                    out.append(cl)
    return out
def split33(L,pts,must=None):
    out=[]
    for S in combinations(pts,6):
        if must is not None and must not in S: continue
        lam=[(-1)**i*L.chi(*(S[:i]+S[i+1:])) for i in range(6)]
        for f in combinations(lam,4): out.append(list(f)); out.append([-x for x in f])
    return out
class Pattern:
    """n ring corners, tets, objects; kinds as in the text format"""
    def __init__(self,idx,n,tets,objs,told=(),mode='nopar'):
        self.idx,self.n,self.tets,self.objs,self.told,self.mode=idx,n,tets,objs,told,mode
def read(fn):
    P=[];cur=None
    for l in open(fn):
        s=l.split()
        if not s: continue
        if s[0]=='pattern': cur=Pattern(int(s[1]),0,[],[]); P.append(cur)
        elif s[0]=='nodes': cur.n=int(s[1]); cur.tets=[tuple(map(int,x.split(','))) for x in s[2:]]
        elif s[0]=='told': cur.told=[tuple(map(int,x.split(','))) for x in s[1:]]
        elif s[0]=='mode': cur.mode=s[1]
        elif s[0]=='T': cur.objs.append(('T',s[1],tuple(map(int,s[2:5])),s[5]))
        elif s[0] in 'MH': cur.objs.append((s[0],s[1],tuple(map(int,s[2:5]))))
        elif s[0]=='S': cur.objs.append(('S',tuple(map(int,s[1:3]))))
    return P
class Model:
    def __init__(self,P,parity=False,full=True):
        """full: the tetrahedra of the part are used too (the occurrence contains them)"""
        self.P=P; L=self.L=Lits(); n=P.n
        self.parity=parity
        used=set(range(n))
        if not full:
            used=set()
            for o in P.objs: used|=set(o[1] if o[0]=='S' else o[2])
        tri=[]; ring=set(); own=set(); surf=[]; marks=[]
        for o in P.objs:
            if o[0]=='S': ring.add(frozenset(o[1])); continue
            tri.append((o[1],o[2]))
            for a,b in combinations(o[2],2): own.add(frozenset((a,b)))
            if o[0]=='M': c,l,r=o[2]; ring|={frozenset((c,l)),frozenset((c,r))}; surf.append((o[1],o[2])); marks.append((o[1],o[2]))
            if o[0]=='H': surf.append((o[1],o[2]))
        ps={frozenset(e) for s,t in tri if s=='p' for e in combinations(t,2)}
        qs={frozenset(e) for s,t in tri if s=='q' for e in combinations(t,2)}
        ring|=ps&qs                      # a side of both fans is a ring side
        self.named=[0,1]+[c+2 for c in sorted(used)]
        self.nr=n+2 if not parity else n+3      # number of r
        self.g=n+2 if parity else None
        u=lambda t:tuple(x+2 for x in t)
        end={'p':0,'q':1}
        # facts: (T, list of points beyond)
        F={}
        for e in ring:
            F[tuple(sorted((0,1)+u(e)))]=()
        for s,t in tri: F[tuple(sorted((1-end[s],)+u(t)))]=(end[s],)
        for s,t in surf: F[tuple(sorted((end[s],)+u(t)))]=()
        for s,(c,l,r) in marks:
            for x in (l,r): F[tuple(sorted((0,1,c+2,x+2)))]=()
        if full:
            for t in P.tets: F[tuple(sorted(u(t)))]=(0,1)
        self.F=F
        self.free4={tuple(sorted((0,1)+u(e))) for e in ring if e in own}   # (P2')
        self.kinds=[(s,u(t),k) for o in P.objs if o[0]=='T' for s,t,k in [(o[1],o[2],o[3])] if k!='*']
        self.build()
    def geom(self,pts,must=None):
        """clauses that hold for all corners in pts (named ones, g, r)"""
        L=self.L; C=gp(L.chi,pts,5,must)+split33(L,pts,must)
        for T,B in self.F.items():
            if B: ref=-L.chi(*T,B[0])
            else: ref=None
            for x in pts:
                if x in T: continue
                l=L.chi(*T,x)
                if ref is None: ref=l; continue
                if x in B:
                    if x!=B[0]: C+=[[l,ref],[-l,-ref]]
                else: C+=[[l,-ref],[-l,ref]]
        return C
    def build(self):
        L=self.L; nm=self.named; pts=nm+([self.g] if self.parity else [])
        C=self.geom(pts)
        rc=nm[2:]
        for t in combinations(rc,3): C.append([L.chi(0,1,*t)])       # circular order
        self.rclauses=self.geom(nm+[self.nr],must=self.nr)
        C+=gp(L.s,pts,4)
        # known empties
        for T,B in self.F.items():
            ref=[x for x in nm if x not in T and x not in B]
            for sg in (1,-1):
                if B: C.append([-sg*L.chi(*T,B[0]),L.N(T,sg)])
                elif ref: C.append([sg*L.chi(*T,ref[0]),L.N(T,sg)])
        self.allowedT=[]
        for T in combinations(nm,4):
            for sg in (1,-1): C+=self.rules(T,sg)
        for s,t,k in self.kinds:
            v=0 if s=='p' else 1; T=(1-v,)+t
            five=(v,)+T; pos={'5':five,'X':(1-v,)}.get(k) or (int(k[2:])+2,)
            for x in five: C.append([self.mu(five,x)*(1 if x in pos else -1)] if False else self.muclause(five,x,x in pos))
        C=[c if isinstance(c[0],int) else c for c in C]
        self.C=[]
        for c in C:
            if c and isinstance(c[0],list): self.C+=c
            else: self.C.append(c)
    def muclause(self,five,x,plus):
        """mu_x = -s(F)chi(F;x), F = five without x; list of two clauses"""
        L=self.L; F=[y for y in five if y!=x]; a=L.s(*F); b=L.chi(*F,x)
        return [[a,b],[-a,-b]] if plus else [[a,-b],[-a,b]]
    def rules(self,T,sg):
        L=self.L; nm=self.named; out=[]
        N=L.N(T,sg); oth=[v for v in nm if v not in T]
        hasend=0 in T or 1 in T
        b={v:sg*L.chi(*T,v) for v in oth}         # literal: v lies on side sg
        # (i)
        if hasend and not (0 in T and 1 in T and T not in self.free4):
            out.append([-N]+[b[v] for v in oth]+[sg*L.s(*T)])
        conds=[[]] if hasend else [[-b[0]],[-b[1]]]
        for v in oth:
            Fs=[tuple(y for y in T+(v,) if y!=x) for x in T]       # facets omitting x
            # signs with v on side sg: mu_v=-s(T)*sg ; mu_x=-s(F)chi(F;x)
            chi_const=[]
            for x,Fx in zip(T,Fs):
                # chi(F;x) relative to chi(T;v)=sg
                chi_const.append(sg*psign(tuple(Fx)+(x,))*psign(tuple(T)+(v,)))
            mu=[-sg*L.s(*T)]+[-c*L.s(*Fx) for c,Fx in zip(chi_const,Fs)]
            for e in itertools.product((1,-1),repeat=5):
                pr=e[0]*e[1]*e[2]*e[3]*e[4]
                if pr<0:
                    for c in conds:
                        if c==[-b[v]] : out.append([-N,-b[v]]+[-z*m for z,m in zip(e,mu)])
                        else: out.append([-N,-b[v]]+c+[-z*m for z,m in zip(e,mu)])
                else:
                    npos=e.count(1)
                    if npos==5 or (npos==1 and e[0]==-1): continue
                    if not hasend and v not in (0,1): continue
                    out.append([-N,-b[v]]+[b[w] for w in oth if w!=v]+[-z*m for z,m in zip(e,mu)])
        if self.parity:
            g=self.g; out.append([-N,-sg*L.chi(*T,g)])
            rep=[]
            for i in range(4):
                t=list(T); t[i]=g; rep.append(L.s(*t))
            for e in itertools.product((1,-1),repeat=5):
                if e[0]*e[1]*e[2]*e[3]*e[4]<0:
                    # (P2'): T={p,q,c,c'} without own fan triangle only when a named corner lies beyond it
                    cc=conds if not(0 in T and 1 in T and T not in self.free4) else [[-b[v]] for v in oth]
                    for c in cc: out.append([-N]+c+[-z*m for z,m in zip(e,[sg*L.s(*T)]+rep)])
        return out
    def run(self,tmax=600,onmodel=None):
        t0=time.time(); L=self.L
        named5=[L.V(('c',f)) for f in combinations(self.named,5)]
        self.learned=[]
        M=Solver(name='cadical153',bootstrap_with=self.C) if False else Solver(name='glucose4',bootstrap_with=self.C)
        # second model: named corners get their values by assumptions; named relations are not needed
        R=Solver(name='glucose4',bootstrap_with=self.rclauses)
        rv=self.nr; rounds=0
        # rules indexed by T,sg for the check whether they are broken
        ru={(T,sg):[c for c in self.rules(T,sg)] for T in combinations(self.named,4) for sg in (1,-1)}
        try:
            while True:
                rounds+=1
                if time.time()-t0>tmax: return 'TIME'
                if not M.solve(): return 'IMPOSSIBLE'
                m=M.get_model(); val=lambda l:(m[abs(l)-1]>0)==(l>0)
                new=0
                A=[x if val(x) else -x for x in named5]
                for (T,sg),cl in ru.items():
                    N=L.N(T,sg)
                    if val(N): continue
                    if all(any(val(l) for l in c if l!=-N) for c in cl): continue
                    tgt=sg*L.chi(*T,rv)
                    if R.solve(assumptions=A+[tgt]): continue
                    core=[x for x in R.get_core() if x!=tgt]
                    i=0
                    while i<len(core):
                        c2=core[:i]+core[i+1:]
                        if R.solve(assumptions=c2+[tgt]): i+=1
                        else:
                            k=set(R.get_core()); core=[x for x in c2 if x in k]
                    self.learned.append((T,sg,core)); M.add_clause([-x for x in core]+[N]); new+=1
                    if new>=30: break
                if not new:
                    self.model=m
                    if onmodel is None: return 'POSSIBLE'
                    M.add_clause(onmodel(val))
        finally:
            self.rounds=rounds; self.time=time.time()-t0; M.delete(); R.delete()
def decide(P,tmax=600):
    """cheap forms first"""
    for full,par in ((False,False),(True,False)):   # rule (iv) is never used here
        M=Model(P,par,full); r=M.run(tmax)
        yield full,par,r,M
        if r=='IMPOSSIBLE': return
if __name__=='__main__':
    PS=read(sys.argv[1]); sel=range(len(PS)) if len(sys.argv)<3 else eval(sys.argv[2])
    for i in sel:
        for full,par,r,M in decide(PS[i],float(sys.argv[3]) if len(sys.argv)>3 else 300):
            print(PS[i].idx,'n',PS[i].n,'tets',len(PS[i].tets),'part' if full else 'objects','parity' if par else 'nopar',r,'rounds',M.rounds,'learned',len(M.learned),'%.1fs'%M.time,flush=True)
