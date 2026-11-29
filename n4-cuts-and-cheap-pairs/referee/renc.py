#!/usr/bin/env python3
"""Referee's own chirotope encoder (written from the definitions in CLAIMS.md / the published README, not from the
authors' code).  Differences from the authors' encoder:
  * orientation of a facet: the literal of det(C_i, C_{i+1}, C_j, C_{j+1}) in CYCLIC order of the surviving labels
    (no moment curve, no floating point);
  * facet terms are direct 5-literal ANDs, no XNOR auxiliaries;
  * cardinalities: hand-written two-sided totalizer (authors: pysat sequential counter);
  * selectors guard only the root literal of a totalizer;
  * solver: Glucose 4 by default (authors: CaDiCaL 1.5.3)."""
import itertools, sys, time

def parity(t):
    s=1
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]>t[j]: s=-s
    return s

class CNF:
    def __init__(self): self.n=0; self.cl=[]
    def new(self): self.n+=1; return self.n
    def add(self,*c): self.cl.append(list(c))
    def AND(self,lits):
        y=self.new()
        for l in lits: self.add(-y,l)
        self.add(y,*[-l for l in lits]); return y
    def XOR(self,a,b):
        y=self.new(); self.add(-y,a,b); self.add(-y,-a,-b); self.add(y,-a,b); self.add(y,a,-b); return y
    def totalizer(self,lits,cap):
        """returns out[1..m] (list index k-1), m=min(len,cap): out_k <=> at least k of lits are true (both directions).
        With truncation at cap: out_k exact for k<=cap."""
        nodes=[[l] for l in lits]
        if not nodes: return []
        while len(nodes)>1:
            nxt=[]
            for q in range(0,len(nodes)-1,2):
                A,B=nodes[q],nodes[q+1]; m=min(len(A)+len(B),cap)
                R=[self.new() for _ in range(m)]
                for i in range(len(A)+1):
                    for j in range(len(B)+1):
                        if i+j==0: continue
                        # (>=): A>=i and B>=j  => R>=i+j
                        if i+j<=m:
                            c=[R[i+j-1]]
                            if i>0: c.append(-A[i-1])
                            if j>0: c.append(-B[j-1])
                            self.add(*c)
                        # (<=): A<=i and B<=j => R<=i+j, i.e. not A_{i+1} and not B_{j+1} => not R_{i+j+1}
                    for j in range(len(B)+1):
                        k=i+j+1
                        if k<=m:
                            c=[-R[k-1]]
                            if i<len(A): c.append(A[i])
                            if j<len(B): c.append(B[j])
                            self.add(*c)
                nxt.append(R)
            if len(nodes)%2: nxt.append(nodes[-1])
            nodes=nxt
        return nodes[0]

class Chiro(CNF):
    def __init__(self,V,gp=True):
        super().__init__(); self.V=V
        self.var={S:self.new() for S in itertools.combinations(range(V),4)}
        self.nchi=self.n
        if gp: self.grassmann_pluecker()
        self._term={}
    def lit(self,t):
        """literal 'det(C_t0,C_t1,C_t2,C_t3) > 0' for an ordered 4-tuple of distinct labels"""
        return self.var[tuple(sorted(t))]*parity(t)
    def grassmann_pluecker(self):
        # [pqab][pqcd] - [pqac][pqbd] + [pqad][pqbc] = 0  =>  the three signed terms are not all of one sign
        V=self.V
        for p,q in itertools.combinations(range(V),2):
            rest=[x for x in range(V) if x!=p and x!=q]
            for a,b,c,d in itertools.combinations(rest,4):
                A,B=self.lit((p,q,a,b)),self.lit((p,q,c,d))
                C,D=self.lit((p,q,a,c)),self.lit((p,q,b,d))
                E,F=self.lit((p,q,a,d)),self.lit((p,q,b,c))
                # term1>0 <=> A==B ; term2>0 <=> C!=D ; term3>0 <=> E==F
                for x in (1,-1):
                    for y in (1,-1):
                        for z in (1,-1):
                            # all positive: A=x,B=x, C=y,D=-y, E=z,F=z   -> block
                            self.add(-x*A,-x*B,-y*C,y*D,-z*E,-z*F)
                            # all negative: A=x,B=-x, C=y,D=y, E=z,F=-z -> block
                            self.add(-x*A,x*B,-y*C,-y*D,-z*E,z*F)
    # ---- degree seen from v on the polygon with cyclic label list `labels` ----
    def terms(self,labels,v):
        """(plus,minus): literals 'facet contributes +1' / '-1' to M_4(v) = degree with u -> -C_v."""
        n=len(labels); plus=[]; minus=[]
        for i in range(n):
            for j in range(i+2,n):
                if (j+1)%n==i: continue
                rows=(labels[i],labels[(i+1)%n],labels[j],labels[(j+1)%n])
                if v in rows: continue
                key=(rows,v)
                if key not in self._term:
                    L0=self.lit(rows)
                    Lr=[self.lit(tuple(v if q==r else rows[q] for q in range(4))) for r in range(4)]
                    # -C_v in open cone  <=>  every coordinate of C_v negative  <=>  Lr != L0 for all r
                    self._term[key]=(self.AND([L0]+[-l for l in Lr]), self.AND([-L0]+Lr))
                p,m=self._term[key]; plus.append(p); minus.append(m)
        return plus,minus
    def counter(self,plus,minus,lo=None,hi=None):
        """returns function ge(K)-> literal for (#plus-#minus >= K) (None=always true, 0=never)"""
        lits=list(plus)+[-m for m in minus]; off=len(minus)
        ks=[k+off for k in (lo,hi) if k is not None]
        cap=min(len(lits),max(ks)+1) if ks else len(lits)
        out=self.totalizer(lits,max(cap,1))
        def ge(K):
            k=K+off
            if k<=0: return None
            if k>len(lits): return 0
            assert k<=len(out), "totalizer truncated too early"
            return out[k-1]
        return ge
    def require(self,g,guard=None,neg=False):
        """assert literal g (as returned by ge) or its negation, optionally under a guard literal (guard => ...)"""
        pre=[] if guard is None else [-guard]
        if g is None:
            if neg: self.add(*pre)
            return
        if g==0:
            if not neg: self.add(*pre)
            return
        self.add(*(pre+[-g if neg else g]))
    def deg_eq(self,labels,v,d):
        p,m=self.terms(labels,v); ge=self.counter(p,m,d,d+1)
        self.require(ge(d)); self.require(ge(d+1),neg=True)
    def deg_ge(self,labels,v,d):
        p,m=self.terms(labels,v); ge=self.counter(p,m,d,d); self.require(ge(d))
    def deg_le(self,labels,v,d,guard=None):
        p,m=self.terms(labels,v); ge=self.counter(p,m,d+1,d+1); self.require(ge(d+1),guard=guard,neg=True)
    # ---- cuts ----
    def cuts_at_most(self,cap):
        V=self.V
        for a,b,c in itertools.combinations(range(V),3):
            side={x:self.lit((a,b,c,x)) for x in range(V) if x not in (a,b,c)}   # sign of h.C_x, h _|_ C_a,C_b,C_c
            free=[]; 
            for x in range(V):
                y=(x+1)%V
                if x in side and y in side: free.append(self.XOR(side[x],side[y]))
            for fill in itertools.product((True,False),repeat=3):
                f=dict(zip((a,b,c),fill)); ch=list(free); fixed=0
                for x in range(V):
                    y=(x+1)%V
                    if x in f and y in f: fixed+=(f[x]!=f[y])
                    elif x in f: ch.append(-side[y] if f[x] else side[y])
                    elif y in f: ch.append(-side[x] if f[y] else side[x])
                bound=cap-fixed
                if bound<0: self.add(); continue
                if bound>=len(ch): continue
                out=self.totalizer(ch,bound+1); self.add(-out[bound])

def solve(F,solver="g4",assumptions=(),proof=None,want=False):
    from pysat.solvers import Solver
    name={"g4":"glucose4","cd19":"cadical195","cd15":"cadical153","mc":"maplechrono","m22":"minisat22","g42":"glucose42"}[solver]
    t=time.time()
    S=Solver(name=name,bootstrap_with=F.cl,with_proof=bool(proof))
    r=S.solve(assumptions=list(assumptions)); mod=None
    if r and want:
        ms=S.get_model(); mod={k:(1 if ms[v-1]>0 else -1) for k,v in F.var.items()}
    if (not r) and proof:
        with open(proof,"w") as fh:
            for l in S.get_proof(): fh.write(l+"\n")
    S.delete()
    return ("sat" if r else "unsat"),time.time()-t,mod

def write_cnf(F,path):
    with open(path,"w") as fh:
        fh.write(f"p cnf {F.n} {len(F.cl)}\n")
        for c in F.cl: fh.write(" ".join(map(str,c))+" 0\n")

def real_assumptions(F,C):
    """unit assumptions fixing chi to the chirotope of the integer map C (exact)"""
    from exactA import det4
    out=[]
    for S,v in F.var.items():
        d=det4(*[C[s] for s in S]); assert d!=0
        out.append(v if d>0 else -v)
    return out
