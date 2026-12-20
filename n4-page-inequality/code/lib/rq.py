"""A1: independent exact implementation of (refined) Lemma Q.  Integers only."""
import random, itertools
class Deg(Exception): pass
def sg(x): return (x > 0) - (x < 0)
def det3(a,b,c): return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def det4(a,b,c,d):
    s=0
    for i in range(4):
        m=[[r[k] for k in range(4) if k!=i] for r in (b,c,d)]
        s += (-1)**i * a[i]*det3(*m)
    return s
E=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def cross3(a,b,c): return tuple(det4(a,b,c,e) for e in E)   # n.x = det(a,b,c,x)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(k,a): return tuple(k*x for x in a)
def ker5(vs):
    # coefficients r_i with sum r_i v_i = 0 (5 vectors in R^4)
    return [(-1)**i * det4(*[vs[k] for k in range(5) if k!=i]) for i in range(5)]
def edge_tri(q0,q1,a,b,c):
    """signed crossing of short arc q0->q1 with spherical triangle (a,b,c): sign det(a,b,c,q1) if crossing, else 0"""
    r = ker5([q0,q1,a,b,c]); s=[sg(t) for t in r]
    if 0 in s: raise Deg
    if s[0]==s[1] and s[2]==s[3]==s[4]==-s[0]:
        d = det4(a,b,c,q1)
        if d==0: raise Deg
        return sg(d)
    return 0
def chain_int(K, tris):
    return sum(edge_tri(K[i],K[(i+1)%len(K)],a,b,c) for i in range(len(K)) for (a,b,c) in tris)
def lk(H, K, p):
    return chain_int(K, [(p, H[i], H[(i+1)%len(H)]) for i in range(len(H))])
def ncross(nrm, P):
    c=0
    for i in range(len(P)):
        s1, s2 = sg(dot(nrm,P[i])), sg(dot(nrm,P[(i+1)%len(P)]))
        if s1==0 or s2==0: raise Deg
        c += s1 != s2
    return c
def coeff2(z, v, y):
    for i in range(4):
        for k in range(i+1,4):
            d = v[i]*y[k]-v[k]*y[i]
            if d:
                lam = z[i]*y[k]-z[k]*y[i]; mu = v[i]*z[k]-v[k]*z[i]
                if not all(z[t]*d == lam*v[t]+mu*y[t] for t in range(4)): raise AssertionError('span')
                return sg(lam)*sg(d), sg(mu)*sg(d)
    raise Deg
def on_short(z, a, b):
    l,m = coeff2(z,a,b)
    if l==0 or m==0: raise Deg
    return l>0 and m>0
def build(H, nr, n0, longmode='forced'):
    """Lemma Q construction. longmode: 'forced' = short arc unless h_j∩S0 on it (Fable step 1);
       returns yp, Ypieces, Qtris, nlong"""
    n=len(H); yp=[]
    for j in range(n):
        y = cross3(nr[j-1], nr[j], n0); z = cross3(nr[j-1], nr[j], nr[(j+1)%n]); v=H[j]
        hits=[on_short(z,v,yy) or on_short(neg(z),v,yy) for yy in (y,neg(y))]
        if sum(hits)!=1: raise AssertionError('direction')
        yp.append(y if not hits[0] else neg(y))
    pieces=[]; Q=[]; nlong=0
    for j in range(n):
        v,w=H[j],H[(j+1)%n]; a,b=yp[j],yp[(j+1)%n]
        d0,d1=dot(n0,v),dot(n0,w); hit=None
        if sg(d0)*sg(d1)<0: hit=add(sc(abs(d1),v),sc(abs(d0),w))
        if hit is not None and on_short(hit,a,b):
            m=neg(add(a,b)); pc=[(a,m),(m,b)]; nlong+=1
        else: pc=[(a,b)]
        pieces+=pc
        Q.append([(v,w,b)]+[(v,d,c) for (c,d) in reversed(pc)])
    return yp,pieces,Q,nlong
def tri_contains3(p,o,c,d):
    """p in open cone(o,c,d) (all in a 3-space): solve p = al o + be c + ga d"""
    r = ker5([p,o,c,d,(7,-3,5,11)])  # cheap trick won't work; use 4 vectors in 3-space instead
def in_cone3(p, o, c, d, n0):
    k = next(i for i in range(4) if n0[i]!=0)
    pr = lambda x: tuple(x[i] for i in range(4) if i!=k)
    P,O,C,D = map(pr,(p,o,c,d))
    D0 = det3(O,C,D)
    if D0==0: raise Deg
    al = det3(P,C,D); be = det3(O,P,D); ga = det3(O,C,P)
    if 0 in (al,be,ga): raise Deg
    s=sg(D0); return sg(al)==s and sg(be)==s and sg(ga)==s
def mult(p, o, pieces, n0):
    return sum(sg(det4(o,c,d,n0))*in_cone3(p,o,c,d,n0) for (c,d) in pieces)
def rv(rng,R=10**6): return tuple(rng.randint(-R,R) for _ in range(4))
def sphere_pts(n0, rng, N, R=10**6):
    # random points in S_0: project random vectors
    out=[]
    nn=dot(n0,n0)
    for _ in range(N):
        x=rv(rng,R); out.append(tuple(nn*xi - dot(n0,x)*ni for xi,ni in zip(x,n0)))
    return out
def instance(rng, n, nK, R=10**6, H=None):
    H = H or [rv(rng,R) for _ in range(n)]
    nr = [cross3(H[j],H[(j+1)%n],rv(rng,R)) for j in range(n)]
    n0 = rv(rng,R)
    K = [rv(rng,R) for _ in range(nK)]
    return H,nr,n0,K
def check(H,nr,n0,K,rng,npts=0):
    n=len(H)
    yp,pieces,Q,nlong = build(H,nr,n0)
    p = rv(rng); o = sphere_pts(n0,rng,1)[0]
    L = lk(H,K,p)
    qj=[chain_int(K,T) for T in Q]; y0=chain_int(K,[(o,c,d) for (c,d) in pieces])
    cj=[ncross(nr[j],K) for j in range(n)]; c0=ncross(n0,K); b0=ncross(n0,H)
    # winding values at K's crossing points with S0
    vals=[]
    for i in range(len(K)):
        a,b=K[i],K[(i+1)%len(K)]; da,db=dot(n0,a),dot(n0,b)
        if sg(da)*sg(db)<0:
            pt=add(sc(abs(db),a),sc(abs(da),b)); vals.append(mult(pt,o,pieces,n0))
    oscK = max(vals)-min(vals) if vals else 0
    osc_all=None
    if npts:
        vv=[mult(x,o,pieces,n0) for x in sphere_pts(n0,rng,npts)]+vals
        osc_all=max(vv)-min(vv)
    return dict(lk=L, ident=(sum(qj)+y0==L), perj=all(2*abs(q)<=c for q,c in zip(qj,cj)),
                y0=y0, c0=c0, b0=b0, nlong=nlong, oscK=oscK, osc_all=osc_all,
                old=sum(cj)/2+n*c0/2, new=sum(cj)/2+(n+b0)*c0/4, new_long=sum(cj)/2+(n+nlong)*c0/4,
                y0_new=4*abs(y0)<=(n+b0)*c0, osc_ok=(osc_all is None or 2*osc_all<=n+nlong))
