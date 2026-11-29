# Exact test of two-removal statements on the cyclic polytope C(V,4), in the chirotope (sign-of-minors) relaxation.
# Self-contained version of t2sat.py + wsat.py (2026-11-28).  Needs numpy and python-sat.
#
# A "map" is a vector C_v in R^4 at each vertex v = 0..V-1 of C(V,4) (all 4x4 minors nonzero); its degree is M_4(v),
# the signed number of facets G not containing v in whose basis C_v has 4 negative coordinates (the same at every v).
# Everything depends only on chi = signs of the minors:  sign of coordinate i of C_v in basis G = chi(G, g_i -> v)*chi(G),
# facet sign s_G = eps_G * chi(G), eps_G from the moment curve.
#
# Statement tested, for a set PAIRS of vertex pairs and a bound b:
#     every map of degree d >= 0 on C(V,4) has a pair {j,k} in PAIRS with  d - deg(map without j,k) <= b.
# SAT asks for a counterexample of degree d:  M_4(v) = d for all v, and for EVERY {j,k} in PAIRS and every vertex v
# outside it,  M_4(v) on C(V-2,4) (the remaining vertices, same cyclic order)  <=  d - b - 1.
# Every real counterexample satisfies all clauses, so UNSAT is a proof that none exists at that d.  SAT proves nothing
# by itself (non-realisable chirotopes are allowed).  Negative d: by reflection.
#   mode "all": PAIRS = all pairs (statement T2);  "adj": only neighbours {j, j+1} on the cycle (stronger statement);
#   "gapG": only pairs {j, j+G};  "none": no pair clauses (control: which degrees exist at all).
import sys, itertools, time, numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def perm_sign(t):
    s=1
    for i in range(len(t)):
        for j in range(i):
            if t[j]>t[i]: s=-s
    return s
def cyc_facets(labels):
    n=len(labels); F=set()
    for i in range(n):
        for j in range(n):
            a={i,(i+1)%n,j,(j+1)%n}
            if len(a)==4: F.add(tuple(sorted(labels[x] for x in a)))
    return sorted(F)
class Enc:
    def __init__(s,V):
        s.V=V; s.pool=IDPool(); s.cl=[]
        s.var={S:s.pool.id(('x',S)) for S in itertools.combinations(range(V),4)}
        for sig in itertools.combinations(range(V),2):
            rest=[x for x in range(V) if x not in sig]
            for a,b,c,d in itertools.combinations(rest,4):
                # [s a b][s c d] - [s a c][s b d] + [s a d][s b c] = 0, all products nonzero: not all three terms of one sign
                L=[s.chi(sig+(a,b)),s.chi(sig+(c,d)),s.chi(sig+(a,c)),s.chi(sig+(b,d)),s.chi(sig+(a,d)),s.chi(sig+(b,c))]
                for bits in itertools.product((0,1),repeat=6):
                    t1=1 if bits[0]==bits[1] else -1; t2=-(1 if bits[2]==bits[3] else -1); t3=1 if bits[4]==bits[5] else -1
                    if t1==t2==t3: s.cl.append([(-l if bt else l) for l,bt in zip(L,bits)])
        s.cache={}
        t=np.arange(1,V+1)/V; s.P=np.stack([t,t**2,t**3,t**4],1)
    def chi(s,t): return s.var[tuple(sorted(t))]*perm_sign(t)
    def new(s): return s.pool.id(('aux',s.pool.top+1))
    def xnor(s,a,b):
        y=s.new(); s.cl+=[[-y,a,-b],[-y,-a,b],[y,a,b],[y,-a,-b]]; return y
    def AND(s,L):
        y=s.new(); s.cl+=[[-y,l] for l in L]+[[y]+[-l for l in L]]; return y
    def atleast(s,plus,minus,K,top):
        """clauses for  #plus - #minus >= K"""
        lits=list(plus)+[-m for m in minus]; b=K+len(minus)
        if b>len(lits): return [[]],top
        if b<=0: return [],top
        c=CardEnc.atleast(lits=lits,bound=b,top_id=top,encoding=EncType.seqcounter)
        return c.clauses,c.nv
    def term(s,G,v,e):
        """(literal for contribution +1, literal for -1) of facet G (sign e*chi(G)) to M_4(v)"""
        key=(G,v)
        if key not in s.cache:
            pos=[]
            for i in range(4):
                H=list(G); H[i]=v; pos.append(s.xnor(s.chi(tuple(H)),s.chi(G)))
            s.cache[key]=s.AND([-l for l in pos])
        c=s.cache[key]; sG=s.chi(G)*e
        return s.AND([sG,c]), s.AND([-sG,c])
    def m4(s,labels,v):
        F=cyc_facets(labels); cen=s.P[labels].mean(0); plus=[]; minus=[]
        for G in F:
            if v in G: continue
            e=int(np.sign(np.linalg.det(s.P[list(G)]-cen)))
            p,m=s.term(G,v,e); plus.append(p); minus.append(m)
        return plus,minus
def pairs_of(V,mode):
    if mode=="all": return list(itertools.combinations(range(V),2))
    if mode=="none": return []
    if mode=="one": return [(0,1)]          # a single neighbouring pair (all are equivalent by the rotation symmetry of C(V,4))
    if mode=="single": return [(0,)]        # a single vertex (Lemma A)
    if mode.startswith("win"): return [(j,j+1) for j in range(int(mode[3:]))]   # W consecutive neighbouring pairs {0,1},{1,2},...
    g=1 if mode=="adj" else int(mode[3:])
    return sorted({tuple(sorted((j,(j+g)%V))) for j in range(V)})
def build(V,d,b,mode):
    E=Enc(V); cls=[]; allv=list(range(V))
    full=[E.m4(allv,v) for v in range(V)]
    subs=[]
    for jk in pairs_of(V,mode):
        lab=[x for x in allv if x not in jk]
        for v in lab: subs.append(E.m4(lab,v))
    top=E.pool.top
    for p,m in full:
        c,top=E.atleast(p,m,d,top); cls+=c          # M_4(v) >= d
        c,top=E.atleast(m,p,-d,top); cls+=c         # M_4(v) <= d
    for p,m in subs:
        c,top=E.atleast(m,p,b+1-d,top); cls+=c      # M_4(v) on the smaller polytope <= d - b - 1
    return E,cls
def run(V,d,b,mode="all",want_model=False):
    E,cls=build(V,d,b,mode)
    if any(len(c)==0 for c in cls): return ('unsat',0.0,None) if want_model else ('unsat',0.0)
    S=Cadical153(bootstrap_with=E.cl+cls); t0=time.time()
    r=S.solve(); mod=None
    if r and want_model:
        ms=set(S.get_model()); mod={k:(1 if v in ms else -1) for k,v in E.var.items()}
    S.delete()
    return (('sat' if r else 'unsat'),time.time()-t0,mod) if want_model else (('sat' if r else 'unsat'),time.time()-t0)
if __name__=="__main__":     # t2enc.py V mode shift d1 d2 ...      (bound b = floor((V-3)/2) + shift)
    V=int(sys.argv[1]); mode=sys.argv[2]; b=(V-3)//2+int(sys.argv[3])
    for d in map(int,sys.argv[4:]):
        t0=time.time(); r,t=run(V,d,b,mode)
        print(f"V = {V}  pairs = {mode}  bound b = {b}  degree {d}: {r}  (solve {t:.1f} s, total {time.time()-t0:.1f} s)",flush=True)
