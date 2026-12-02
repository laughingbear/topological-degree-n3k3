# Half-space sets of a map (vectors C_0..C_{V-1} in R^4, all 4x4 minors nonzero) and "proved shapes" at odd V.
import sys, itertools, math, random
import os; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-adjacent-pairs','verify')]  # own folder; exact.py of addendum 9
from exact import det4, Map
def chis(C):
    V=len(C); return {S: (1 if det4([C[k] for k in S])>0 else -1) for S in itertools.combinations(range(V),4)}
def psign(T):
    s=1; T=list(T)
    for i in range(4):
        for j in range(i+1,4):
            if T[i]>T[j]: s=-s
    return s
def halfspace_sets(C, hmax, chi=None):
    """all U with |U|<=hmax such that some linear l has l>0 exactly on U (generic). Via the extreme rays l0 = C_a x C_b x C_c."""
    V=len(C); chi=chi or chis(C); out=set()
    for T in itertools.combinations(range(V),3):
        sg={}
        for k in range(V):
            if k in T: continue
            Q=T+(k,); sg[k]=psign(Q)*chi[tuple(sorted(Q))]
        for s in (1,-1):
            P0=[k for k in sg if s*sg[k]>0]
            if len(P0)>hmax: continue
            for r in range(0,min(3,hmax-len(P0))+1):
                for sub in itertools.combinations(T,r):
                    U=frozenset(P0)|frozenset(sub)
                    if 0<len(U): out.add(U)
    return out
def adj(i,j,V): return (i-j)%V in (1,V-1)
def blocks(U,V):
    return [u for u in U if (u-1)%V not in U]          # block starts
def is_sparse(U,V): return all((u+1)%V not in U for u in U)
def is_Q(U,V):
    pairs=[u for u in U if (u+1)%V in U]
    if len(pairs)!=1: return False
    y=pairs[0]; x=(y+1)%V
    if (y-1)%V in U or (x+1)%V in U: return False      # a block of length >= 3
    Z=[z for z in U if z not in (y,x)]
    for z in Z:
        if (z-y)%V in (V-2,V-1,2,3): return False       # z must be in {y+4..y-3}
    return all(not adj(a,b,V) for a,b in itertools.combinations(Z,2))
def is_G(U,V):
    if len(U)!=4 or V<9: return False
    return any(frozenset({(r-2)%V,r,(r+1)%V,(r+3)%V})==U for r in range(V))
def proved(U,V):
    """hand-proved depth law at odd V for a half-space set of this shape"""
    if len(U)<=2: return 'h<=2'
    if is_sparse(U,V): return 'P'
    if is_Q(U,V): return 'Q'
    if is_G(U,V): return 'G'
    return None
def canon(U,V):
    best=None
    for r in range(V):
        for sgn in (1,-1):
            W=tuple(sorted((sgn*(u-r))%V for u in U))
            if best is None or W<best: best=W
    return best
def gaps(U,V):
    """cyclic gap sequence of a canonical form, as a readable label"""
    W=sorted(canon(U,V)); return tuple(((W[(i+1)%len(W)]-W[i])%V) for i in range(len(W)))
def trigmap(V, scale=10**6, eps=0, rng=None):
    C=[[round(scale*(-1)**i*f(k*math.pi*i/V)) for f,k in ((math.cos,1),(math.sin,1),(math.cos,3),(math.sin,3))] for i in range(V)]
    if eps and rng: C=[[c+rng.randint(-eps,eps) for c in row] for row in C]
    return C
