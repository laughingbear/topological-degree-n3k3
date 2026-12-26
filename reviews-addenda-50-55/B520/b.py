# section 2(b) exact: p_i=y/Y^2-2x/Y, Y=4*8^i ; q_i mirror; p=0,p^=Mx; q=0,q^=M(1-x); w_j=(4/5)y/y_j^2-(9/5)/y_j
from fractions import Fraction as F
import sys
for N in (4,6,8,12):
    M=F(10**6)
    Y=[F(4*8**i) for i in range(-1,N+1)];yj=[F(8**j) for j in range(N)]
    fl=lambda x,y:[y/t**2-2*x/t for t in Y]+[F(0),M*x]
    gl=lambda x,y:[y/t**2-2*(1-x)/t for t in Y]+[F(0),M*(1-x)]
    w=lambda j,y:F(4,5)*y/yj[j]**2-F(9,5)/yj[j]
    res=[]
    for j in range(N):
        ok=[]
        for x in (F(0),F(1)):
            # on the line find roots of G(y)=f+g-w_j : for each lin piece pair; check hub j active and f (or g) wall there
            hit=0
            A=[(F(1)/t**2,-2*x/t) for t in Y]+[(F(0),F(0)),(F(0),M*x)]
            B=[(F(1)/t**2,-2*(1-x)/t) for t in Y]+[(F(0),F(0)),(F(0),M*(1-x))]
            for a in A:
                for b in B:
                    s=a[0]+b[0]-F(4,5)/yj[j]**2; c=a[1]+b[1]+F(9,5)/yj[j]
                    if s==0: continue
                    y=-c/s
                    f=fl(x,y);g=gl(x,y)
                    if a[0]*y+a[1]==min(f) and b[0]*y+b[1]==min(g):
                        if min(f)+min(g)==w(j,y) and all(w(k,y)>w(j,y) for k in range(N) if k!=j):
                            side=f if x==0 else g
                            if side.count(min(side))==2 and min(side)==0: hit+=1
            ok.append(hit)
        res.append(tuple(ok))
    print(N,'crossings of x=0 and x=1 per hub',res)
