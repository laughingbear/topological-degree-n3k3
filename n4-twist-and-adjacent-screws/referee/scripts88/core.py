"""Batch 88 referee: own exact-integer primitives (written from the definitions).
Points are integer vectors in R^4 representing rays (points of S^3). Edge [u,w] = short arc = cone(u,w)."""
import random, itertools
class Deg(Exception): pass
def sg(x): return (x>0)-(x<0)
def det4(m):
    a,b,c,d=m
    # Laplace on 2x2 minors (exact ints)
    def m2(r,s,i,j): return r[i]*s[j]-r[j]*s[i]
    pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    comp={(0,1):(2,3),(0,2):(1,3),(0,3):(1,2),(1,2):(0,3),(1,3):(0,2),(2,3):(0,1)}
    sgnp={(0,1):1,(0,2):-1,(0,3):1,(1,2):1,(1,3):-1,(2,3):1}
    return sum(sgnp[p]*m2(a,b,*p)*m2(c,d,*comp[p]) for p in pairs)
def neg(v): return tuple(-t for t in v)
def kernel5(v):
    """r with sum r_i v_i = 0, r_i = (-1)^i det(others)"""
    return [(-1)**i*det4([v[k] for k in range(5) if k!=i]) for i in range(5)]
def arc_tri(q0,q1,a,b,c):
    return arc_tri_safe(q0,q1,a,b,c)
def edges(P, closed=True):
    n=len(P); return [(P[i],P[(i+1)%n]) for i in range(n)] if closed else [(P[i],P[i+1]) for i in range(n-1)]
def I_curve_chain(K, tris):
    """K: list of oriented arcs (q0,q1); tris: list of (coef, (a,b,c))"""
    return sum(cf*arc_tri(q0,q1,*t) for (q0,q1) in K for (cf,t) in tris)
def cone_chain(L, c):
    return [(1,(c,L[i],L[(i+1)%len(L)])) for i in range(len(L))]
def lk(K, L, rng=None, tries=6):
    """lk(K,L) = I(K, cone_c(L)) for closed polygons K, L (vertex lists)."""
    rng=rng or random.Random(12345)
    for _ in range(tries):
        c=tuple(rng.randint(-10**9,10**9) for _ in range(4))
        try: return I_curve_chain(edges(K), cone_chain(L,c))
        except Deg: continue
    raise Deg('lk')
def D(p0,p1,p2,y): return det4([p0,p1,p2,y])
def flip_odd(G):  # 1-based odd indices = 0-based even positions
    return [neg(p) if k%2==0 else p for k,p in enumerate(G)]
def A_(G): return [neg(p) for p in G]

NAUX=(7919,-104729,1299709,15485863)
def cone_coords_sign(q,a,b,c,n=NAUX):
    """q in span(a,b,c): signs of (alpha,beta,gamma) in q = alpha a + beta b + gamma c"""
    d=det4([a,b,c,n])
    if d==0: raise Deg('aux')
    s=sg(d)
    return (s*sg(det4([q,b,c,n])), s*sg(det4([a,q,c,n])), s*sg(det4([a,b,q,n])))
from fractions import Fraction as Fr
def lin_forms(a,b,c,n=NAUX):
    d=det4([a,b,c,n])
    if d==0: raise Deg('aux')
    s=sg(d)
    return [lambda q:s*det4([q,b,c,n]), lambda q:s*det4([a,q,c,n]), lambda q:s*det4([a,b,q,n])]
def arc_meets_closed_cone(q0,q1,a,b,c):
    """q0,q1 in span(a,b,c): does cone(q0,q1) minus 0 meet closed cone(a,b,c)?  exact interval test on segment q0+l(q1-q0)"""
    lo,hi=Fr(0),Fr(1)
    for f in lin_forms(a,b,c):
        f0,f1=f(q0),f(q1)        # affine in l: f0 + l (f1-f0) >= 0
        if f0>=0 and f1>=0: continue
        if f0<0 and f1<0: return False
        r=Fr(f0,f0-f1)            # root
        if f0<0: lo=max(lo,r)
        else: hi=min(hi,r)
    return lo<=hi
def arc_tri_safe(q0,q1,a,b,c):
    """signed intersection number of the short arc q0->q1 with the oriented spherical triangle cone(a,b,c);
    sign = sg det(a,b,c,q1).  Raises Deg if the intersection is not transversal in the interior."""
    if det4([a,b,c,NAUX])==0: raise Deg('aux')
    d0=det4([a,b,c,q0]); d1=det4([a,b,c,q1])
    if d0 and d1:
        if sg(d0)==sg(d1): return 0
        pt=tuple(abs(d1)*u+abs(d0)*w for u,w in zip(q0,q1))
        s=cone_coords_sign(pt,a,b,c)
        if 0 in s:
            if min(s)<0: return 0
            raise Deg('hits triangle boundary')
        return sg(d1) if min(s)>0 else 0
    if d0==0 and d1==0:
        if arc_meets_closed_cone(q0,q1,a,b,c): raise Deg('arc in plane meets triangle')
        return 0
    q=q0 if d0==0 else q1
    s=cone_coords_sign(q,a,b,c)
    if min(s)<0: return 0
    raise Deg('endpoint in closed triangle')
def I_safe(K, tris):
    return sum(cf*arc_tri_safe(q0,q1,*t) for (q0,q1) in K for (cf,t) in tris)
