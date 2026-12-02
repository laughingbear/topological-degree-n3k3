# max of an integer combination of fan terms w_u(L^(N)) (side +1 / -1) at pattern level, optional Radon 5-sets and GP 6-sets
import sys, itertools
import os; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-sparse-and-V14','solver')]  # own folder; pat.py of addendum 7
import pat
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
class L(pat.Enc):
    def __init__(s,V): super().__init__(V); s.cnt={}
    def termlits(s,u,N,sd=1):
        V=s.V; u%=V; N=tuple(sorted(k%V for k in N)); P,M=s.fan(u,N,sd); return P+[-q for q in M], len(M)
    def radon(s,Q):
        Q=tuple(sorted(q%s.V for q in Q)); lits=[(-1)**i*s.var[tuple(q for q in Q if q!=Q[i])] for i in range(5)]; s.cl+=[lits,[-l for l in lits]]
    def circ(s,Q):
        Q=tuple(sorted(q%s.V for q in Q)); return [(-1)**i*s.var[tuple(q for q in Q if q!=Q[i])] for i in range(5)]
def maxcomb(V, terms, radon=(), extra=None, lo=-200, hi=200, assume=()):
    """terms: list of (coef>0 int, u, N, side). returns max of sum coef*w. extra(e) may add clauses."""
    best=None
    def sat(K):
        e=L(V)
        for Q in radon: e.radon(Q)
        lits=[]; nm=0
        for c,u,N,sd in terms:
            for _ in range(c):
                l,m=e.termlits(u,N,sd); lits+=l; nm+=m
        if extra: extra(e)
        bd=K+nm
        if bd>len(lits): return False
        cc=[] if bd<=0 else CardEnc.atleast(lits=lits,bound=bd,top_id=e.n,encoding=EncType.totalizer).clauses
        s=Cadical153(bootstrap_with=e.cl+cc); r=s.solve(assumptions=list(assume)); s.delete(); return r
    # binary search
    a,b=lo,hi
    if not sat(a): return None
    while a<b:
        mid=(a+b+1)//2
        if sat(mid): a=mid
        else: b=mid-1
    return a
