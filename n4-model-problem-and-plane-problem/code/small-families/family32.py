# THE FAMILY: a^2 p's, a^2 q's, a^2 hubs, a^3 edge-disjoint members (exact, fractions)
from fractions import Fraction as F
from exact import member
import sys
def base(a):
    e=F(1,8*a)                             # eps
    p=[(F(1,2*i),F(0),F(i,2)) for i in range(1,a+1)]              # p_i = s/(2i)+i/2
    q=[(F(-1),-2*e*e*j,e*e*j*j) for j in range(1,a+1)]            # q_j = -s-2e^2 j w+e^2 j^2
    X=[];pts=[]
    for i in range(1,a+1):
        for j in range(1,a+1):
            t=i+e*j; X.append((2*t,F(1),t*t)); pts.append((i*i+2*i*e*j,F(j)))   # hub: 2t f+g=t^2
    return e,p,q,X,pts
def family(a,k):
    e,p,q,X,pts=base(a)
    # copy s: v -> z=R*B_s(v-V_s), V_s=(s,s^2), B_s(u)=lam(u)*(1,-1/e^2)+mu*u_x*(1,0), lam(u)=u_y-2s u_x
    mu=F(1,8*k); R=F(10**6)*a**6; PP=[];QQ=[];pt={}
    for s in range(k):
        V=(F(s),F(s*s)); # z1=R(lam+mu ux), z2=-R lam/e^2
        def pull(c):
            A=R*c[0];B=-R*c[1]/(e*e)       # c.z = A(lam+mu ux)+B lam
            gx=-2*s*(A+B)+A*mu; gy=A+B
            return (gx,gy,c[2]-gx*V[0]-gy*V[1])
        PP+=[pull(c) for c in p];QQ+=[pull(c) for c in q]
        for m,z in enumerate(pts):
            lam=-z[1]*e*e/R; ux=(z[0]/R-lam)/mu; uy=lam+2*s*ux
            i,j=divmod(m,a); pt[s*a+i,s*a+j,m]=(V[0]+ux,V[1]+uy)
    return PP,QQ,X,pt
if __name__=='__main__':
    for a in range(1,int(sys.argv[1])+1):
        P,Q,X,pt=family(a,a)
        ev=lambda c,v:c[0]*v[0]+c[1]*v[1]+c[2]
        ok=True;seen=set()
        for (i,j,x),v in pt.items():
            al=ev(P[i],v);be=ev(Q[j],v)
            ok&=all(ev(c,v)>al for l,c in enumerate(P) if l!=i) and all(ev(c,v)>be for l,c in enumerate(Q) if l!=j)
            ok&=all((X[y][0]*al+X[y][1]*be-X[y][2]==0) if y==x else (X[y][0]*al+X[y][1]*be-X[y][2]<0) for y in range(len(X)))
            for key in (('pq',i,j),('px',i,x),('qx',j,x)): ok&=key not in seen; seen.add(key)
        if a<=3: ok&=all(member(P,Q,X,*m) is not None for m in pt)
        print('a',a,'sizes',len(P),len(Q),len(X),'members',len(pt),'all exact tests passed:',ok,flush=True)
