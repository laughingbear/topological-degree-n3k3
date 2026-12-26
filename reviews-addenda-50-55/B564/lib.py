"""Exact tests for grids of triangles (cones over 3 corners in R^4). Python integers/fractions decide."""
import json, itertools, random
from fractions import Fraction as F
from math import gcd, sqrt
import numpy as np
from scipy.optimize import linprog

def dot(u,v): return sum(a*b for a,b in zip(u,v))
def det(M):                                    # Laplace, whole numbers
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
def rref(M):
    M=[[F(x) for x in r] for r in M]; piv=[]; r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[x/q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                q=M[i][c]; M[i]=[x-q*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    return M[:r],piv
def rank(M): return len(rref(M)[1])
def nullspace(E,n):
    if not E: return [[int(i==j) for j in range(n)] for i in range(n)]
    R,piv=rref(E); out=[]
    for f in range(n):
        if f in piv: continue
        v=[F(0)]*n; v[f]=F(1)
        for row,p in zip(R,piv): v[p]=-row[f]
        L=1
        for x in v: L=L*x.denominator//gcd(L,x.denominator)
        out.append([int(x*L) for x in v])
    return out

# Alternative (one of the two always holds, never both), for columns with a flag "strict":
#  (P) lam>=0, sum lam_i col_i = 0, some strict lam_i > 0
#  (D) y with y.col_i >= 0 for all i and > 0 for all strict i
def check_P(cols,strict,lam):
    return (all(l>=0 for l in lam) and any(l>0 and s for l,s in zip(lam,strict))
            and all(sum(l*c[k] for l,c in zip(lam,cols))==0 for k in range(len(cols[0]))))
def check_D(cols,strict,y):
    for c,s in zip(cols,strict):
        v=dot(c,y)
        if v<0 or (s and v==0): return False
    return True

def exact_simplex(cols,strict):
    """Phase 1 simplex, fractions, Bland's rule. Returns ('P',lam) or ('D',y); both checked."""
    n=len(cols); d=len(cols[0]); m=d+1
    A=[[F(c[k]) for c in cols] for k in range(d)]+[[F(int(bool(s))) for s in strict]]
    b=[F(0)]*d+[F(1)]
    T=[A[i]+[F(int(i==j)) for j in range(m)]+[b[i]] for i in range(m)]
    basis=[n+i for i in range(m)]
    z=[-sum(T[i][j] for i in range(m)) if (j<n or j==n+m) else F(0) for j in range(n+m+1)]
    while True:
        e=next((j for j in range(n) if z[j]<0),None)
        if e is None: break
        best=None
        for i in range(m):
            if T[i][e]>0:
                q=(T[i][-1]/T[i][e],basis[i])
                if best is None or q<best[0]: best=(q,i)
        r=best[1]; p=T[r][e]; T[r]=[x/p for x in T[r]]
        for i in range(m):
            if i!=r and T[i][e]:
                q=T[i][e]; T[i]=[x-q*y if y else x for x,y in zip(T[i],T[r])]
        q=z[e]; z=[x-q*y if y else x for x,y in zip(z,T[r])]
        basis[r]=e
    if z[-1]==0:
        lam=[F(0)]*n
        for i,bv in enumerate(basis):
            if bv<n: lam[bv]=T[i][-1]
        assert check_P(cols,strict,lam); return 'P',lam
    # reduced cost of artificial i is 1-pi_i ; pi.col<=0 , pi.b>0
    pi=[1-z[n+i] for i in range(m)]
    y=[-x for x in pi[:d]]
    assert check_D(cols,strict,y); return 'D',y

def guess_D(cols,strict,eq):
    """floating point LP proposes y (eq: indices i with y.col_i=0 forced); result checked exactly."""
    n=len(cols[0]); N=nullspace([cols[i] for i in eq],n)
    if not N: return None
    Nf=np.array([[float(x) for x in v] for v in N]); nr=np.linalg.norm(Nf,axis=1)
    Q,R=np.linalg.qr((Nf/nr[:,None]).T)       # orthonormal coordinates
    idx=[i for i in range(len(cols)) if strict[i]]
    C=np.array([[float(x) for x in cols[i]] for i in idx]); C/=np.linalg.norm(C,axis=1)[:,None]
    G=C@Q; k=G.shape[1]
    res=linprog([0]*k+[-1],A_ub=np.hstack([-G,np.ones((len(idx),1))]),b_ub=np.zeros(len(idx)),
                bounds=[(-1,1)]*k+[(None,1)],method='highs')
    if res.x is None or res.x[-1]<=1e-13: return None
    c=np.linalg.solve(R,res.x[:k])            # coefficients for N_i/|N_i|
    co=[F(float(ci))/F(float(ni)) for ci,ni in zip(c,nr)]  # exact fractions from here on
    y=[sum(a*v[j] for a,v in zip(co,N)) for j in range(n)]
    L=1
    for x in y: L=L*x.denominator//gcd(L,x.denominator)
    y=[int(x*L) for x in y]
    return (y,res.x[-1]) if check_D(cols,strict,y) else None

def decide(cols,strict,eq,stat=None):
    g=guess_D(cols,strict,eq)
    if g:
        if stat is not None: stat['lp']+=1; stat['minmargin']=min(stat['minmargin'],float(g[1]))
        return 'D',g[0]
    if stat is not None: stat['simplex']+=1
    return exact_simplex(cols,strict)

def pair_system(X,T,U):
    S=set(T)&set(U); cols=[X[i] for i in T]+[[-x for x in X[i]] for i in U]
    strict=[i not in S for i in T]+[i not in S for i in U]
    return cols,strict,[i for i in range(3) if not strict[i]]
def triple_system(X,T):
    """unknowns: weights of x1,z2,x2,z3,x3,z1 ; equations d1-d3=0, d2-d3=0 with
       d1=x1-z2, d2=x2-z3, d3=x3-z1. y=(w1,w2), w3=-w1-w2."""
    cols=[];strict=[];eq=[]
    for i in range(3):
        A,B=T[i],T[(i+1)%3]; S=set(A)&set(B)
        for sgn,tri in ((1,A),(-1,B)):
            for v in tri:
                p=[sgn*x for x in X[v]]; o=[0]*4; q=[-x for x in p]
                cols.append([p+o,o+p,q+q][i]); strict.append(v not in S)
                if v in S and sgn==1: eq.append(len(cols)-1)
    return cols,strict,eq
def halfspace(X): return decide([list(x) for x in X],[True]*len(X),[])
