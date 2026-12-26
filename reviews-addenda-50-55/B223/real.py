# exact whole-number tests of the statements in RULES.md on real shapes, real vectors
import random, itertools as it, sys
from fractions import Fraction as Fr
from collections import Counter, defaultdict
def det(M):
    M=[list(r) for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
C=it.combinations
def chi_of(P):
    return {S:sg(det([[1]+list(P[i]) for i in S])) for S in C(range(len(P)),5)}
def D_of(W): return {T:sg(det([W[i] for i in T])) for T in C(range(len(W)),4)}
def split6(chi,S):   # signs of the affine dependency of six points
    return [(-1)**i*chi[S[:i]+S[i+1:]] for i in range(6)]
def neighbourly(chi,n):
    return all(x!=0 for x in chi.values()) and all(sum(split6(chi,S))==0 for S in C(range(n),6))
def lam(chi,D,S):    # S sorted 5-tuple -> dict corner->sign
    return {S[i]:chi[S]*(-1)**i*D[S[:i]+S[i+1:]] for i in range(5)}
def side(chi,T,w):   # which side of T is w: sign of chi with w put first
    S=tuple(sorted(T+(w,))); return chi[S]*(-1)**S.index(w)
def sides(chi,n):    # T -> (set on + side, set on - side)
    r={}
    for T in C(range(n),4):
        a=[w for w in range(n) if w not in T and side(chi,T,w)>0]
        r[T]=(frozenset(a),frozenset(w for w in range(n) if w not in T and w not in a))
    return r
def grow(n,rng,tries=4000):   # shape with all edges, not only cyclic
    ts=sorted(rng.sample(range(-9,10),6)); P=[(t,t*t,t**3,t**4) for t in ts]
    P=[tuple(100*c+rng.randint(-3,3) for c in p) for p in P]
    if not neighbourly(chi_of(P),6): return None
    while len(P)<n:
        for _ in range(tries):
            k=rng.randint(2,5); Q=rng.sample(P,k); w=[rng.random()**3 for _ in Q]
            if rng.random()<.7: w[-1]*=-rng.random()
            s=sum(w)
            if abs(s)<.05: continue
            x=tuple(round(sum(a*q[i] for a,q in zip(w,Q))/s*(1)+rng.choice([0,1,-1])*rng.random()*10) for i in range(4))
            if neighbourly(chi_of(P+[x]),len(P)+1): P.append(x); break
        else: return None
    return P
def cyc(n,rng):
    ts=sorted(rng.sample(range(-2*n,2*n),n)); P=[(t,t*t,t**3,t**4) for t in ts]; rng.shuffle(P); return P
