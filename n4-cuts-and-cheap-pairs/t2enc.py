# Copy of the encoder class from claude/code/topdeg4/t2/t2enc.py (2026-11-28), reduced to what otest.py needs.
import sys, itertools, time, numpy as np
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
