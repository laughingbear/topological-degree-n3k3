"""Batch 89 referee: own exact-integer primitives (written fresh from the definitions in a45/README sec 1-3).
A point of S^3 is an integer vector in R^4 (a ray). The edge [u,w] is the short arc = {s u + t w : s,t >= 0} / scaling.
lk(K,L) := signed count of crossings of the arcs of K with the 2-chain cone_c(L) = sum_i cone(c, l_i, l_{i+1}).
Sign at a crossing of arc q0->q1 with oriented triangle cone(a,b,c): sg det(a,b,c,q1).  Any global sign convention
is irrelevant for the claims (they are mirror-symmetric or are checked in both orientations)."""
import random
class Deg(Exception): pass
def sg(x): return (x>0)-(x<0)
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def det4(a,b,c,d):
    # cofactor expansion along the last column-entry index
    rows=(a,b,c,d); s=0
    for k in range(4):
        minor=[[r[i] for i in range(4) if i!=3] for idx,r in enumerate(rows) if idx!=k]
        term=rows[k][3]*det3(*minor)
        s += term if (k+3)%2==0 else -term
    return s
def neg(v): return tuple(-t for t in v)
AUX=(1000003,-999983,7777777,-3141593)
def arc_tri(q0,q1,a,b,c):
    """signed crossing of short arc q0->q1 with cone(a,b,c); Deg on any non-transversal/boundary situation."""
    d0=det4(a,b,c,q0); d1=det4(a,b,c,q1)
    if d0==0 or d1==0:
        # the arc meets span(a,b,c) only at an endpoint (or lies in it): count 0 if it misses the closed triangle
        if arc_misses_closed_tri(q0,q1,a,b,c,d0==0,d1==0): return 0
        raise Deg('arc meets closed triangle non-transversally')
    if (d0>0)==(d1>0): return 0
    # crossing point pt = |d1| q0 + |d0| q1 (positive combination, lies on span(a,b,c))
    dn=det4(a,b,c,AUX)
    if dn==0: raise Deg('aux')
    w0,w1=abs(d1),abs(d0)
    al=w0*det4(q0,b,c,AUX)+w1*det4(q1,b,c,AUX)
    be=w0*det4(a,q0,c,AUX)+w1*det4(a,q1,c,AUX)
    ga=w0*det4(a,b,q0,AUX)+w1*det4(a,b,q1,AUX)
    s=sg(dn); al,be,ga=s*sg(al),s*sg(be),s*sg(ga)
    if 0 in (al,be,ga):
        if min(al,be,ga)<0: return 0
        raise Deg('triangle boundary')
    if al>0 and be>0 and ga>0: return sg(d1)
    return 0
def coeffs(q,a,b,c):
    dn=det4(a,b,c,AUX)
    if dn==0: raise Deg('aux')
    s=sg(dn)
    return (s*det4(q,b,c,AUX), s*det4(a,q,c,AUX), s*det4(a,b,q,AUX))   # = |dn| * (alpha,beta,gamma) for q in span
def arc_misses_closed_tri(q0,q1,a,b,c,z0,z1):
    from fractions import Fraction as Fr
    if z0 and z1:
        f0=coeffs(q0,a,b,c); f1=coeffs(q1,a,b,c)
        lo,hi=Fr(0),Fr(1)
        for u,v in zip(f0,f1):       # need u + l (v-u) >= 0 on some l in [0,1]
            if u>=0 and v>=0: continue
            if u<0 and v<0: return True
            r=Fr(u,u-v)
            if u<0: lo=max(lo,r)
            else: hi=min(hi,r)
        return lo>hi
    q=q0 if z0 else q1
    return min(coeffs(q,a,b,c))<0
def lk(K,L,seed=1,tries=8):
    rng=random.Random(seed)
    for _ in range(tries):
        c=tuple(rng.randint(-10**12,10**12) for _ in range(4))
        try:
            n=len(K); m=len(L); tot=0
            for i in range(n):
                q0,q1=K[i],K[(i+1)%n]
                for k in range(m):
                    tot+=arc_tri(q0,q1,c,L[k],L[(k+1)%m])
            return tot
        except Deg: continue
    raise Deg('lk failed')
def V_(G): return len(G)
def p(G,j): return G[(j-1)%len(G)]          # 1-based labels
def anti(G): return [neg(v) for v in G]
def twist(G): return [neg(v) if (j%2==1) else v for j,v in zip(range(1,len(G)+1),G)]   # negate odd labels
def halves(G):
    V=len(G); H=[p(G,i) for i in range(2,V+1,2)]; Q=[p(G,i) for i in range(1,V+1,2)]; return H,Q
def x_(G): return lk(G,anti(G))
def x2_(G):
    H,Q=halves(G); return lk(G,anti(H))+lk(G,anti(Q))
def sigma_(G):
    H,Q=halves(G); return x_(H)+x_(Q)
def Dj(G,j,y): return det4(p(G,j-1),p(G,j),p(G,j+1),y)
def AB_(G):
    V=len(G); A=[];B=[]
    for j in range(1,V+1):
        adj={(j-2)%V,(j-1)%V,j%V,(j+1)%V}   # edge e_i=[p_i,p_{i+1}], i mod V
        a=b=0
        for i in range(1,V+1):
            if i%V in adj: continue
            d0,d1=Dj(G,j,p(G,i)),Dj(G,j,p(G,i+1))
            if d0==0 or d1==0: raise Deg('AB')
            if (d0>0)!=(d1>0): a+=1
            else: b+=1
        A.append(a);B.append(b)
    return A,B
def beta_(G):
    """beta_j = # edges f_k=[p_{k-1},p_{k+1}] of the half containing f_j (k = j mod 2) strictly crossing P_j
       (edges with an endpoint on P_j, i.e. k in {j-2,j,j+2}, excluded)."""
    V=len(G); out=[]
    for j in range(1,V+1):
        c=0
        for k in range(1,V+1):
            if (k-j)%2: continue
            if (k-j)%V in (0,2,V-2): continue
            d0,d1=Dj(G,j,p(G,k-1)),Dj(G,j,p(G,k+1))
            if d0==0 or d1==0: raise Deg('beta')
            if (d0>0)!=(d1>0): c+=1
        out.append(c)
    return out
def mpar_(G):
    """(S1) m_par = sum_{j odd} I(Gamma_ev,-Delta_j) + sum_{j even} I(Gamma_od,-Delta_j)"""
    V=len(G); H,Q=halves(G); s=0
    for j in range(1,V+1):
        K=H if j%2 else Q; n=len(K)
        a,b,c=neg(p(G,j-1)),neg(p(G,j)),neg(p(G,j+1))
        for i in range(n): s+=arc_tri(K[i],K[(i+1)%n],a,b,c)
    return s
def mirror(G): return [(-v[0],)+tuple(v[1:]) for v in G]
