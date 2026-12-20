"""Independent exact-integer geometry on S^3 (reviewer's own code, batch 78)."""
import random
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def det4(a,b,c,d):
    M=[a,b,c,d]; s=0
    for j in range(4):
        minor=[[M[i][jj] for jj in range(4) if jj!=j] for i in range(1,4)]
        s+=(-1)**j*M[0][j]*det3(*minor)
    return s
def sg(x): return (x>0)-(x<0)
def neg(v): return tuple(-x for x in v)
def cross4(u,v,w):
    E=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    return tuple(det4(u,v,w,e) for e in E)   # cross4(u,v,w).y = det(u,v,w,y)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
class Degen(Exception): pass
def ker5(vs):
    """kappa with sum kappa_i vs_i = 0 for 5 vectors in R^4"""
    return [(-1)**i*det4(*[vs[j] for j in range(5) if j!=i]) for i in range(5)]
def seg_cone3(a,b,P,Q,R):
    """does short arc (a,b) meet the open spherical triangle (P,Q,R)?  returns True/False, raises Degen"""
    k=ker5([a,b,P,Q,R])
    if 0 in k: raise Degen
    s=sg(k[0])
    return sg(k[1])==s and sg(k[2])==sg(k[3])==sg(k[4])==-s
def lk(A,B,p):
    """cone convention of the brief: sum over i,j with [b_j,b_j+1] crossing (p,a_i,a_i+1) of sgn det(p,a_i,a_i+1,b_j+1)"""
    tot=0; m=len(A); n=len(B)
    for i in range(m):
        a0,a1=A[i],A[(i+1)%m]
        for j in range(n):
            b0,b1=B[j],B[(j+1)%n]
            if seg_cone3(b0,b1,p,a0,a1):
                d=det4(p,a0,a1,b1)
                if d==0: raise Degen
                tot+=sg(d)
    return tot
def rvec(rng,M=10**6):
    return tuple(int(rng.gauss(0,1)*M) for _ in range(4))
def perturb(P,rng,M=10**9,r=50):
    out=[]
    for p in P:
        import math
        nrm=math.sqrt(sum(float(c)**2 for c in p))
        out.append(tuple(int(round(M*c/nrm))+rng.randint(-r,r) for c in p))
    return out
def xH(H,rng):
    K=perturb([neg(v) for v in H],rng)
    return lk(H,K,rvec(rng,10**9))
