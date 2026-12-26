# Theorem 1 of helper 7, written from the text; also as vectors in R^5, before and after a small move
from fractions import Fraction as F
import random,sys
from geo import dot
def build(a):
    e=F(1,4*a+1); P=[];Q=[];T=[]
    p=[(F(1,2*i),F(0),F(i,2)) for i in range(1,a+1)]
    q=[(F(-1),-2*e*e*j,e*e*j*j) for j in range(1,a+1)]
    d=(F(1),-1/e**2); mu=F(1)
    ev=lambda c,v:c[0]*v[0]+c[1]*v[1]+c[2]
    while True:
        ok=all((s-r)**2*(c[0]*d[0]+c[1]*d[1])+mu*(s-r)*c[0]>0 for c in p+q for r in range(a) for s in range(a) if r!=s)
        if ok: break
        mu/=2
    pts={(i,j):(i*i+2*i*e*j,F(j)) for i in range(1,a+1) for j in range(1,a+1)}
    def B(r): # matrix
        return ((-2*r*d[0]+mu,d[0]),(-2*r*d[1],d[1]))
    R=F(1)
    while True:
        PP=[];QQ=[]
        for r in range(a):
            b=B(r);v0=(r,r*r)
            for src,dst in((p,PP),(q,QQ)):
                for c in src:
                    g=(R*(c[0]*b[0][0]+c[1]*b[1][0]),R*(c[0]*b[0][1]+c[1]*b[1][1]))
                    dst.append((g[0],g[1],c[2]-g[0]*v0[0]-g[1]*v0[1]))
        H=[(1/(2*(i+e*j)),(i+e*j)/2) for i in range(1,a+1) for j in range(1,a+1)]
        mem=[];good=True
        for r in range(a):
            b=B(r);D=b[0][0]*b[1][1]-b[0][1]*b[1][0]
            for (i,j),u in pts.items():
                v=(r+(b[1][1]*u[0]-b[0][1]*u[1])/D/R, r*r+(-b[1][0]*u[0]+b[0][0]*u[1])/D/R)
                ip,iq,ix=r*a+i-1,r*a+j-1,(i-1)*a+j-1
                pv=[ev(c,v) for c in PP];qv=[ev(c,v) for c in QQ]
                f,g=pv[ip],qv[iq]
                if not(all(x>f for k,x in enumerate(pv) if k!=ip) and all(x>g for k,x in enumerate(qv) if k!=iq)
                   and all((f+t*g-h==0) if k==ix else (f+t*g-h<0) for k,(t,h) in enumerate(H))): good=False
                mem.append((ip,iq,ix,v,f,g))
            
        if good: return PP,QQ,H,mem
        R*=4
        if R>4**40: raise Exception
for a in range(1,6):
    P,Q,H,mem=build(a)
    for s in((0,1),(0,2),(1,2)): assert len({(m[s[0]],m[s[1]]) for m in mem})==len(mem)
    assert all(len({m[4] for m in mem if m[2]==x})==1 for x in range(len(H)))
    C=[(F(1),F(0))+c for c in P];Bv=[(F(0),F(1))+c for c in Q];A=[(F(1),t,F(0),F(0),h) for t,h in H]
    V=C+Bv+A;n=a*a
    def test(V,W):
        for ip,iq,ix,v,f,g in mem:
            # y with y|W = (-f,-g,.,.,1) and y zero on both others: solve 2x2
            c,b=W[ip],W[n+iq]
            r1=-(c[0]*-f+c[1]*-g+c[4]);r2=-(b[0]*-f+b[1]*-g+b[4]);D=c[2]*b[3]-c[3]*b[2]
            y=(-f,-g,(r1*b[3]-c[3]*r2)/D,(c[2]*r2-r1*b[2])/D,F(1))
            for k,w in enumerate(W):
                s=dot(y,w)
                if (s!=0) if k in(ip,n+iq,2*n+ix) else s<=0: return False
        return True
    base=test(V,V); de=F(1)
    while True:
        random.seed(a)
        W=[tuple(x+de*F(random.randint(-9,9),9) for x in w) for w in V[:2*n]]+A
        if test(V,W): break
        de/=16
    print(a,'members',len(mem),'on',n,n,n,'R5 ok',base,'moved ok with same restriction',float(de),
      'bound two-group/members',round((2*(2*n*n*n)**.5+2*n)/a**3,2),flush=True)
