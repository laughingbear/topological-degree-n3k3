# Cross lemmas for "Theorem 12.1 + singles" (L*): two pieces A, B (single or adjacent pair), windows = piece +- 2, disjoint, far apart.
# CROSS(A,B) = sum over all pair-block orderings of {A,B} (internal pair order free) of the cross slots (edge inside the OTHER piece's window)
# of every fan of A and B, in the twist state that ordering gives (Lemma M, fan side +1).  Relations ONLY on the window points:
# (R) on 5-subsets, GP (three-term) on 6-subsets, each switchable.  Prints the exact maximum of CROSS and its average per ordering.
import sys, itertools, time
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
from fr import facets
def psign(T):
    T=list(T); s=1
    for i in range(len(T)):
        for j in range(i+1,len(T)):
            if T[i]>T[j]: s=-s
    return s, tuple(sorted(T))
class Enc:
    def __init__(s,V):
        s.V=V; s.F=facets(V); s.var={S:i+1 for i,S in enumerate(itertools.combinations(range(V),4))}; s.n=len(s.var); s.cl=[]
        s.fac={frozenset(G):G for G in s.F}; s.nR=0; s.nGP=0
    def new(s): s.n+=1; return s.n
    def lit(s,T,N=()):
        sg,S=psign(T); return s.var[S]*sg*(-1)**len(set(T)&set(N))
    def R(s,Q):
        lits=[(-1)**i*s.var[tuple(q for q in Q if q!=Q[i])] for i in range(5)]; s.cl.append(lits); s.cl.append([-l for l in lits]); s.nR+=1
    def gp(s,six):
        for sg in itertools.combinations(six,2):
            a,b,c,d=[k for k in six if k not in sg]
            L=[s.lit(sg+(a,b)),s.lit(sg+(c,d)),s.lit(sg+(a,c)),s.lit(sg+(b,d)),s.lit(sg+(a,d)),s.lit(sg+(b,c))]
            for bits in itertools.product((1,-1),repeat=6):
                t=(bits[0]*bits[1],-bits[2]*bits[3],bits[4]*bits[5])
                if t[0]==t[1]==t[2]: s.cl.append([-b_*l for b_,l in zip(bits,L)])
        s.nGP+=1
    def slot(s,u,j,N):
        """literals (p,m): slot (j,j+1) of the side-+1 fan of u in the map twisted by N (p: value +1, m: value -1)"""
        V=s.V; apex,q=(u-1)%V,(u+1)%V; j1=(j+1)%V; g=s.fac[frozenset((apex,u,j,j1))]; lg=s.lit(g,N)
        sub=[s.lit(tuple(q if x==g[t] else x for x in g),N) for t in range(4) if g[t]!=u]
        p=s.new(); m=s.new()
        s.cl+=[[-p,lg]]+[[-p,-x] for x in sub]+[[p,-lg]+sub]
        s.cl+=[[-m,-lg]]+[[-m,x] for x in sub]+[[m,lg]+[-x for x in sub]]
        return p,m
def win(P,V): return sorted({(c+d)%V for c in P for d in range(-2,3)})
def orderings(A,B):
    out=[]
    for first,second in ((A,B),(B,A)):
        for o1 in itertools.permutations(first):
            for o2 in itertools.permutations(second): out.append(o1+o2)
    return out
def build(V,A,B,useR=True,useGP=True):
    E=Enc(V); W=sorted(set(win(A,V))|set(win(B,V)))
    if useR:
        for Q in itertools.combinations(W,5): E.R(Q)
    if useGP:
        for S in itertools.combinations(W,6): E.gp(S)
    terms=[]; ords=orderings(A,B)
    for o in ords:
        for i,u in enumerate(o):
            N=tuple(sorted(o[:i])); other=B if u in A else A; ow=set(win(other,V))
            for d in range(2,V-2):
                j=(u+d)%V
                if j in ow and (j+1)%V in ow: terms.append(E.slot(u,j,N))
    return E,terms,len(ords),W
def maxcross(V,A,B,useR=True,useGP=True,solver=Cadical153):
    E,terms,no,W=build(V,A,B,useR,useGP)
    lits=[]; nm=0
    for p,m in terms: lits+=[p,-m]; nm+=1
    best=None; K=len(terms)
    # descending thresholds with fresh solver each (small instances)
    lo=-K; hi=K
    while lo<hi:
        mid=(lo+hi+1)//2
        cnf=CardEnc.atleast(lits=lits,bound=mid+nm,top_id=E.n,encoding=EncType.totalizer)
        S=solver(bootstrap_with=E.cl+cnf.clauses); r=S.solve(); S.delete()
        if r: lo=mid
        else: hi=mid-1
    return lo,no,len(terms),len(W),E.nR,E.nGP
if __name__=='__main__':
    V=int(sys.argv[1]) if len(sys.argv)>1 else 21
    cases={'AA':((0,1),(10,11)),'SA':((0,),(9,10)),'AS':((0,1),(10,)),'SS':((0,),(10,))}
    for name,(A,B) in cases.items():
        for useR,useGP in ((False,False),(True,False),(False,True),(True,True)):
            t=time.time(); mx,no,nt,nw,nR,nG=maxcross(V,A,B,useR,useGP)
            print(f'V={V} {name} A={A} B={B} R={useR} GP={useGP}: window points {nw}, (R) sets {nR}, GP sets {nG}, orderings {no}, slot terms {nt}: '
                  f'max CROSS = {mx}, per ordering {mx/no:.3f} ({time.time()-t:.1f} s)',flush=True)
