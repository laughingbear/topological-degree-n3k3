import random, itertools, sys
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.spatial import ConvexHull
def det(M):                      # exact (Bareiss), ints or Fractions
    M=[list(r) for r in M]; n=len(M); s=1; pr=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                a=M[i][j]*M[k][k]-M[i][k]*M[k][j]
                M[i][j]= a//pr if isinstance(a,int) else a/pr
        pr=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def plane(pts):                  # a,b with a.x+b = det[(x,1);(p_i,1)]
    n=len(pts[0]); A=[]
    for c in range(n+1):
        A.append((-1)**c*det([[ (list(p)+[1])[k] for k in range(n+1) if k!=c] for p in pts]))
    return A[:-1],A[-1]
def hull(P,idx=None):
    """oriented facets (tuples, coherent) of conv of P[idx], certified exactly; None if degenerate"""
    n=len(P[0]); idx=list(range(len(P))) if idx is None else list(idx)
    if len(idx)==n+1: cand=[tuple(x for x in idx if x!=y) for y in idx]
    else:
        H=ConvexHull(np.array([[float(c) for c in P[i]] for i in idx]))
        cand=[tuple(sorted(idx[j] for j in s)) for s in H.simplices]
    return certify(P,cand,idx)
def certify(P,cand,idx):
    out=[]; ridge={}
    for f in cand:
        a,b=plane([P[i] for i in f]); ss=set()
        for i in idx:
            if i in f: continue
            ss.add(sg(sum(x*y for x,y in zip(a,P[i]))+b))
        if len(ss)!=1 or 0 in ss: return None
        f=list(f)
        if ss.pop()>0: f[0],f[1]=f[1],f[0]
        out.append(tuple(f))
        for x in f:
            r=frozenset(f)-{x}; ridge[r]=ridge.get(r,0)+1
    if any(c!=2 for c in ridge.values()) or len(set(map(frozenset,out)))!=len(out): return None
    if set().union(*out)!=set(idx): return None
    return out
def perm(a,b):  # sign of perm taking seq a to seq b
    p=[b.index(x) for x in a]; s=1
    for i in range(len(p)):
        for j in range(i): s*= -1 if p[j]>p[i] else 1
    return s
def closed_oriented(K):
    d={}
    for f in K:
        for i,x in enumerate(f):
            r=f[:i]+f[i+1:]; sr=tuple(sorted(r)); d.setdefault(sr,[]).append((-1)**i*perm(list(r),list(sr)))
    return all(sorted(v)==[-1,1] for v in d.values())
def coords(vs,u):  # sign of coordinates of u in basis vs, and sign det
    D=sg(det(vs)); 
    return D,[sg(det(vs[:i]+[u]+vs[i+1:]))*D for i in range(len(vs))]
def rvec(n,B=1000): return [random.randint(-B,B) for _ in range(n)]
def degree(K,C,u):
    d=0
    for f in K:
        D,c=coords([C[v] for v in f],u); assert D and 0 not in c
        if min(c)>0:d+=D
    return d
def fvec(K,n):
    return [len({c for f in K for c in itertools.combinations(sorted(f),j)}) for j in range(1,n+1)]
