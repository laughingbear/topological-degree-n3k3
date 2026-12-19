from fractions import Fraction as F
import random
def Fr(s): return F(s)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross3(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def det3(a,b,c): return dot(a,cross3(b,c))
def sgn(x): return (x>0)-(x<0)
class Degenerate(Exception): pass

def seg_tri(P,Q,a,b,c):
    """signed intersection of segment P->Q with oriented triangle abc; raise on degeneracy"""
    n=cross3(sub(b,a),sub(c,a))
    if n==(0,0,0): return 0  # degenerate triangle, contributes 0
    dp=dot(n,sub(P,a)); dq=dot(n,sub(Q,a))
    if dp==0 or dq==0:
        # endpoint on plane: check if inside closed triangle
        raise Degenerate('endpoint on plane')
    if sgn(dp)==sgn(dq): return 0
    t=dp/(dp-dq); X=tuple(p+t*(q-p) for p,q in zip(P,Q))
    s1=dot(n,cross3(sub(b,a),sub(X,a))); s2=dot(n,cross3(sub(c,b),sub(X,b))); s3=dot(n,cross3(sub(a,c),sub(X,c)))
    if s1==0 or s2==0 or s3==0:
        if (s1>=0 and s2>=0 and s3>=0) or (s1<=0 and s2<=0 and s3<=0): raise Degenerate('on triangle edge')
        return 0
    if (s1>0 and s2>0 and s3>0) or (s1<0 and s2<0 and s3<0):
        return sgn(dot(n,sub(Q,P)))
    return 0

def lk_fan(A,B,apex=None):
    """lk via cone from apex (default A[0]) over A; boundary of cone = A"""
    m=len(A); p=A[0] if apex is None else apex
    tot=0
    for j in range(len(B)):
        P,Q=B[j],B[(j+1)%len(B)]
        for i in range(m):
            tot+=seg_tri(P,Q,p,A[i],A[(i+1)%m])
    return tot

def per_edge_fan(A,B,apex=None):
    m=len(A); p=A[0] if apex is None else apex
    out=[]
    for j in range(len(B)):
        P,Q=B[j],B[(j+1)%len(B)]
        out.append(sum(seg_tri(P,Q,p,A[i],A[(i+1)%m]) for i in range(m)))
    return out

def apply(M,v): return tuple(sum(M[i][k]*v[k] for k in range(3)) for i in range(3))
def det33(M): return det3(M[0],M[1],M[2])

def lk_proj(A,B,M):
    """project by linear map M (det>0) onto first two coords, height = third coord. returns (A-over sum, B-over sum)"""
    A2=[apply(M,v) for v in A]; B2=[apply(M,v) for v in B]
    sA=0; sB=0
    for i in range(len(A2)):
        a0,a1=A2[i],A2[(i+1)%len(A2)]
        for j in range(len(B2)):
            b0,b1=B2[j],B2[(j+1)%len(B2)]
            u=(a1[0]-a0[0],a1[1]-a0[1]); v=(b1[0]-b0[0],b1[1]-b0[1])
            den=u[0]*v[1]-u[1]*v[0]
            if den==0:
                # parallel in projection; check collinear overlap
                w=(b0[0]-a0[0],b0[1]-a0[1])
                if u[0]*w[1]-u[1]*w[0]==0: raise Degenerate('collinear proj')
                continue
            w=(b0[0]-a0[0],b0[1]-a0[1])
            s=(w[0]*v[1]-w[1]*v[0])/den; t=(w[0]*u[1]-w[1]*u[0])/den
            if s<0 or s>1 or t<0 or t>1: continue
            if s in (0,1) or t in (0,1): raise Degenerate('vertex crossing')
            za=a0[2]+s*(a1[2]-a0[2]); zb=b0[2]+t*(b1[2]-b0[2])
            if za==zb: raise Degenerate('intersect')
            sign=sgn(den)  # sign of u x v
            if za>zb: sA+=sign
            else: sB+=sign
    return sA,sB

def randM(rng):
    while True:
        M=[[F(rng.randint(-9,9),rng.randint(1,7)) for _ in range(3)] for _ in range(3)]
        if det33(M)>0: return M

def lk_all(A,B,nproj=4,seed=0):
    rng=random.Random(seed); res=[]
    Ms=[[[1,0,0],[0,1,0],[0,0,1]],[[0,1,0],[0,0,1],[1,0,0]]]
    while len(Ms)<nproj: Ms.append(randM(rng))
    for M in Ms:
        try: res.append(lk_proj(A,B,M))
        except Degenerate as d: res.append(('deg',str(d)))
    try: f=lk_fan(A,B)
    except Degenerate: f='deg'
    try: f2=-lk_fan(B,A)
    except Degenerate: f2='deg'
    return res,f,f2

# --- simplicity / disjointness, exact ---
def seg_seg_3d_intersect(p0,p1,q0,q1):
    """True if closed segments intersect"""
    d1=sub(p1,p0); d2=sub(q1,q0); r=sub(q0,p0)
    n=cross3(d1,d2)
    if n!=(0,0,0):
        if dot(r,n)!=0: return False
        nn=dot(n,n)
        s=dot(cross3(r,d2),n)/nn; t=dot(cross3(r,d1),n)/nn
        return 0<=s<=1 and 0<=t<=1
    # parallel
    if cross3(r,d1)!=(0,0,0): return False
    dd=dot(d1,d1)
    t0=dot(r,d1)/dd; t1=dot(sub(q1,p0),d1)/dd
    lo,hi=min(t0,t1),max(t0,t1)
    return hi>=0 and lo<=1

def is_simple(P):
    n=len(P)
    for i in range(n):
        if P[i]==P[(i+1)%n]: return False
    for i in range(n):
        for j in range(i+1,n):
            a0,a1=P[i],P[(i+1)%n]; b0,b1=P[j],P[(j+1)%n]
            if j==i+1 or (i==0 and j==n-1):
                # adjacent: share one vertex; must not overlap more: check collinear-backtrack
                shared = a1 if j==i+1 else a0
                o1 = a0 if j==i+1 else a1
                o2 = b1 if j==i+1 else b0
                if cross3(sub(o1,shared),sub(o2,shared))==(0,0,0) and dot(sub(o1,shared),sub(o2,shared))>0: return False
                continue
            if seg_seg_3d_intersect(a0,a1,b0,b1): return False
    return True

def disjoint(A,B):
    for i in range(len(A)):
        for j in range(len(B)):
            if seg_seg_3d_intersect(A[i],A[(i+1)%len(A)],B[j],B[(j+1)%len(B)]): return False
    return True

import math
def gauss(A,B):
    # Klenin-Langowski style exact formula for segment pairs (float)
    import numpy as np
    tot=0.0
    A=[np.array([float(x) for x in v]) for v in A]; B=[np.array([float(x) for x in v]) for v in B]
    for i in range(len(A)):
        a0,a1=A[i],A[(i+1)%len(A)]
        for j in range(len(B)):
            b0,b1=B[j],B[(j+1)%len(B)]
            r=[b0-a0,b1-a0,b1-a1,b0-a1]
            ns=[]
            for k in range(4):
                c=np.cross(r[k],r[(k+1)%4]); nc=np.linalg.norm(c)
                ns.append(c/nc if nc>0 else c)
            om=0.0
            for k in range(4):
                om+=math.asin(max(-1,min(1,float(np.dot(ns[k],ns[(k+1)%4])))))
            s=np.sign(np.dot(np.cross(b1-b0,a1-a0),r[0]))
            tot+=om*s
    return tot/(4*math.pi)
