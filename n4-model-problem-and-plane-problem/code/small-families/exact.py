# Exact member test (fractions). p,q: lists of (a,b,c) meaning a*vx+b*vy+c; hubs (s,t,h): s f + t g = h, s,t>0
from fractions import Fraction as F
def member(p,q,X,i,j,x):
    """point v (fractions) proving that (i,j,x) is a member, or None"""
    P,Q=p[i],q[j]; s,t,h=X[x]
    a=s*P[0]+t*Q[0]; b=s*P[1]+t*Q[1]; c=s*P[2]+t*Q[2]-h   # a vx+b vy+c=0
    if a==0 and b==0: return None
    d=a*a+b*b; o=(-a*c/d,-b*c/d); u=(-b,a)
    lo=hi=None
    def con(A,B,C):   # A vx+B vy+C>0 on the line o+r*u
        nonlocal lo,hi
        k=A*u[0]+B*u[1]; m=A*o[0]+B*o[1]+C
        if k==0: return m>0
        r=-m/k
        if k>0: lo=r if lo is None else max(lo,r)
        else: hi=r if hi is None else min(hi,r)
        return True
    for l,R in enumerate(p):
        if l!=i and not con(R[0]-P[0],R[1]-P[1],R[2]-P[2]): return None
    for l,R in enumerate(q):
        if l!=j and not con(R[0]-Q[0],R[1]-Q[1],R[2]-Q[2]): return None
    for y,(s2,t2,h2) in enumerate(X):
        if y!=x and not con(-s2*P[0]-t2*Q[0],-s2*P[1]-t2*Q[1],h2-s2*P[2]-t2*Q[2]): return None
    if lo is not None and hi is not None and lo>=hi: return None
    r=(lo+hi)/2 if lo is not None and hi is not None else (lo+1 if lo is not None else (hi-1 if hi is not None else F(0)))
    return (o[0]+r*u[0],o[1]+r*u[1])
def allmembers(p,q,X): 
    out={}
    for i in range(len(p)):
        for j in range(len(q)):
            for x in range(len(X)):
                v=member(p,q,X,i,j,x)
                if v is not None: out[i,j,x]=v
    return out
def best(mem):
    """largest edge-disjoint subfamily (exact, by SAT core maximisation)"""
    from pysat.examples.rc2 import RC2
    from pysat.formula import WCNF
    ms=sorted(mem); w=WCNF()
    for a in range(len(ms)):
        w.append([a+1],weight=1)
        for b in range(a):
            if sum(u==v for u,v in zip(ms[a],ms[b]))>=2: w.append([-a-1,-b-1])
    with RC2(w) as r: m=r.compute()
    return [ms[k-1] for k in (m or []) if 0<k<=len(ms)]
def fromfloat(np_,nq,nx,z,den=10**6):
    r=lambda u:F(round(float(u)*den),den)
    p=[tuple(r(u) for u in z[3*i:3*i+3]) for i in range(np_)]; o=3*np_
    q=[tuple(r(u) for u in z[o+3*i:o+3*i+3]) for i in range(nq)]; o+=3*nq
    X=[(1-r(z[o+k]),r(z[o+k]),r(z[o+nx+k])) for k in range(nx)]
    return p,q,X
