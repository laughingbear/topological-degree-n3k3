"""All quantities for G1-G7, exact.  1-based vertex labels p_1..p_V; Gamma* flips odd labels (s_i=(-1)^i)."""
import sys,random,itertools; sys.path.insert(0,'/home/claude/review88/rev')
from core import *
def P(G,j): return G[(j-1)%len(G)]
def halves(G):
    V=len(G); H=[P(G,i) for i in range(2,V+1,2)]; Q=[P(G,i) for i in range(1,V+1,2)]; return H,Q   # H=Gamma_ev, Q=Gamma_od
def AB(G):
    V=len(G); A=[];B=[]; cross={}
    for j in range(1,V+1):
        p0,p1,p2=P(G,j-1),P(G,j),P(G,j+1); a=b=0
        adj={(j-2)%V,(j-1)%V,j%V,(j+1)%V}
        for i in range(1,V+1):
            if i%V in adj: continue
            d0,d1=D(p0,p1,p2,P(G,i)),D(p0,p1,p2,P(G,i+1))
            if d0==0 or d1==0: raise Deg('AB')
            c=(d0>0)!=(d1>0); cross[(j,i)]=c
            if c: a+=1
            else: b+=1
        A.append(a);B.append(b)
    return A,B,cross
def betas(G):
    """beta_j: edges f_k (k = j mod 2) of half K_j strictly crossing P_j"""
    V=len(G); out=[]
    for j in range(1,V+1):
        p0,p1,p2=P(G,j-1),P(G,j),P(G,j+1); c=0
        for k in range(j%2 if j%2 else 2, V+1, 2):
            if k%V in {(j-2)%V,j%V,(j+2)%V}: continue
            d0,d1=D(p0,p1,p2,P(G,k-1)),D(p0,p1,p2,P(G,k+1))
            if d0==0 or d1==0: raise Deg('beta')
            if (d0>0)!=(d1>0): c+=1
        out.append(c)
    return out
def xx(G,rng=None): return lk(G,A_(G),rng)
def x2(G,rng=None):
    H,Q=halves(G); return lk(G,A_(H),rng)+lk(G,A_(Q),rng)
def mpar(G):
    """S1: sum_{j odd} I(Gamma_ev, -Delta_j) + sum_{j even} I(Gamma_od, -Delta_j)"""
    V=len(G); H,Q=halves(G); s=0
    for j in range(1,V+1):
        K=H if j%2 else Q
        s+=I_safe(edges(K),[(1,(neg(P(G,j-1)),neg(P(G,j)),neg(P(G,j+1))))])
    return s
def lune_chain(G,j):
    a,b,c=P(G,j-1),P(G,j),P(G,j+1)
    return [(1,(a,b,c)),(-1,(a,neg(b),c))]
def lam_terms(G):
    V=len(G); H,Q=halves(G); out=[]
    for j in range(1,V+1):
        K=H if j%2 else Q
        out.append(I_safe(edges(A_(K)),lune_chain(G,j)))
    return out
def lune_direct(G,j):
    """Direct: crossings of A K_j with P_j that land in the region L_j={al p_{j-1}+t p_j+ga p_{j+1}: al,ga>=0}
       with sign; plus the cyclic crossing-event sign sequence for the alternation check"""
    V=len(G); H,Q=halves(G); K=A_(H if j%2 else Q); n=len(K)
    a,b,c=P(G,j-1),P(G,j),P(G,j+1); tot=0; events=[]
    sides=[sg(D(a,b,c,v)) for v in K]
    # collapse zero (vertices on P_j) runs: event if side before run != side after run
    for i in range(n):
        s0,s1=sides[i],sides[(i+1)%n]
        if s0 and s1 and s0!=s1:
            q0,q1=K[i],K[(i+1)%n]
            d0,d1=D(a,b,c,q0),D(a,b,c,q1)
            pt=tuple(abs(d1)*u+abs(d0)*w for u,w in zip(q0,q1))  # on P_j, on the arc
            al,be,ga=cone_coords_sign(pt,a,b,c)
            if al==0 or ga==0: raise Deg('lune bdry')
            inside = al>0 and ga>0
            sgn=sg(det4([a,b,c,q1]))
            events.append((sgn,inside)); tot+= sgn if inside else 0
    # touching event of the in-plane run
    nz=[i for i in range(n) if sides[i]==0]
    return tot, events, len(nz)
