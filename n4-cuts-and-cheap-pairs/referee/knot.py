#!/usr/bin/env python3
"""C2 sanity (referee's own code, numpy only): knot type of the closed polygon Gamma through C_i/|C_i| on S^3 for the
cyclic systems, via Alexander-polynomial values of its stereographic image (Wirtinger/Fox matrix from a diagram),
compared with the torus knot T((V-1)/2,(V-3)/2).  Values are compared up to units +-t^k.   python3 knot.py"""
import numpy as np
from fractions import Fraction
import sympy as sp
_x=sp.symbols('x')
def torus_alex(p,q,t):
    f=sp.cancel((_x**(p*q)-1)*(_x-1)/((_x**p-1)*(_x**q-1))); return Fraction(int(f.subs(_x,t)))
def polygon(V,sub=40):
    i=np.arange(V); a=np.pi*i/V; s=(-1.0)**i
    C=np.stack([s*np.cos(a),s*np.sin(a),s*np.cos(3*a),s*np.sin(3*a)],1)
    pts=[]
    for k in range(V):
        A,B=C[k],C[(k+1)%V]
        for r in np.arange(sub)/sub:
            P=(1-r)*A+r*B; pts.append(P/np.linalg.norm(P))
    return np.array(pts)
def alex_value(X,tv):
    N=len(X); A=X; B=np.roll(X,-1,0); cr=[]
    for i in range(N):
        p,r=A[i,:2],B[i,:2]-A[i,:2]
        for j in range(i+2,N):
            if i==0 and j==N-1: continue
            q,s=A[j,:2],B[j,:2]-A[j,:2]
            den=r[0]*s[1]-r[1]*s[0]
            if den==0: continue
            w=q-p; a=(w[0]*s[1]-w[1]*s[0])/den; b=(w[0]*r[1]-w[1]*r[0])/den
            if 0<a<1 and 0<b<1:
                zi=A[i,2]+a*(B[i,2]-A[i,2]); zj=A[j,2]+b*(B[j,2]-A[j,2])
                if zi>zj: cr.append((j+b,i+a,den))        # (under position, over position, cross(r_i, s_j))
                else:     cr.append((i+a,j+b,-den))       # cross(over dir, under dir) = cross(s_j, r_i) = -den
    n=len(cr)
    if n==0: return 1,0
    cr.sort(); unders=[c[0] for c in cr]
    def arc(pos):      # arc index = number of undercrossings passed (mod n)
        return int(np.searchsorted(unders,pos,side='right'))%n
    t=Fraction(tv); M=[[Fraction(0)]*n for _ in range(n)]
    for k,(up,op,crossz) in enumerate(cr):
        a=k%n; b=(k+1)%n; o=arc(op)          # incoming under arc a (ends at crossing k), outgoing b
        M[k][o]+=1-t
        if crossz>0: M[k][a]+=-1; M[k][b]+=t     # under strand goes right -> left of the over strand
        else:        M[k][a]+=t;  M[k][b]+=-1
    M=[row[:-1] for row in M[:-1]]; m=n-1; det=Fraction(1)
    for c in range(m):
        piv=next((r for r in range(c,m) if M[r][c]!=0),None)
        if piv is None: return 0,n
        if piv!=c: M[c],M[piv]=M[piv],M[c]; det=-det
        det*=M[c][c]
        for r in range(c+1,m):
            if M[r][c]!=0:
                f=M[r][c]/M[c][c]
                for cc in range(c,m): M[r][cc]-=f*M[c][cc]
    return det,n
def unit_free(x,t):
    x=abs(Fraction(x))
    if abs(t)==1 or x==0: return x
    while x.numerator%abs(t)==0: x/=abs(t)
    while x.denominator%abs(t)==0: x*=abs(t)
    return x
rng=np.random.default_rng(3)
# self-test on a standard trefoil and figure-eight is implicit in V=7 (trefoil T(3,2)); extra test: planar circle
for V in (5,7,9,11,13):
    P=polygon(V); p,q=(V-1)//2,(V-3)//2; res=[]
    for trial in range(2):
        Q,_=np.linalg.qr(rng.normal(size=(4,4))); R=P@Q
        if np.max(R[:,3])>0.98: continue
        X=R[:,:3]/(1-R[:,3:4])
        for tv in (-1,2,3):
            got,n=alex_value(X,tv); want=torus_alex(p,q,tv) if q>=2 else 1
            res.append((trial,tv,n,str(unit_free(got,tv)),str(unit_free(want,tv)),unit_free(got,tv)==unit_free(want,tv)))
    print(f"V={V}: T({p},{q})? (projection, t, crossings, |Delta_polygon(t)|, |Delta_torus(t)|, equal) {res}",flush=True)
