from fractions import Fraction as F
import math, random
def verify(P,Q,B,mem,sgn):
    """mem: (i,j,b,y). sgn=+1 max convention, -1 min convention. strict unique optimum, equality, edge-disjoint"""
    dot=lambda u,v:u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
    s1=set();s2=set();s3=set()
    for i,j,b,y in mem:
        vp=[sgn*dot(p,y) for p in P];vq=[sgn*dot(q,y) for q in Q];vb=[sgn*dot(c,y) for c in B]
        assert vp[i]+vq[j]==vb[b]
        assert all(v<vp[i] for k,v in enumerate(vp) if k!=i) and all(v<vq[j] for k,v in enumerate(vq) if k!=j) and all(v<vb[b] for k,v in enumerate(vb) if k!=b)
        s1.add((i,j));s2.add((i,b));s3.add((j,b))
    assert len(s1)==len(s2)==len(s3)==len(mem)
    r=len(mem)/math.sqrt(len(P)*len(Q)*len(B))
    print('a',len(P),"a'",len(Q),'N',len(B),'family',len(mem),'exact OK; family/sqrt(Naa\')=%.3f; share of 4sqrt2: %.3f, of 2sqrt2: %.3f'%(r,r/32**.5,r/8**.5),flush=True)
def L46(n,rho):
    rng=random.Random(1);sp=2*rho+F(41,10);c0=rho+F(31,10);k=int((n-2*rho-F(52,10))/sp)+1
    C=[(c0+sp*u+F(rng.randint(1,999),10**5),c0+sp*v+F(rng.randint(1,999),10**5)) for u in range(k) for v in range(k)]
    P=[(F(i,n),F(0),F(-i*i,2*n*n)) for i in range(1,n+1)];Q=[(F(0),F(j,n),F(-j*j,2*n*n)) for j in range(1,n+1)]
    B=[(c[0]/n,c[1]/n,(rho*rho-c[0]**2-c[1]**2)/(2*n*n)) for c in C]
    mem=[]
    for b,c in enumerate(C):
        for side in(1,-1):
            I=[i for i in range(1,n+1) if F(rho)/2<=side*(i-c[0])<=rho-1]
            if side<0: I=I[::-1]
            for i in I[::2]:
                u2=(i-c[0])**2-rho**2; t0=float(c[1])+side*math.sqrt(float(-u2)); 
                for j in sorted(range(int(t0)-2,int(t0)+4),key=lambda j:abs(j-t0)):
                    # u2+(t-c1)^2=(t-j)^2
                    t=(j*j-c[1]**2-u2)/(2*(j-c[1]))
                    if abs(t-j)<F(1,2) and (t-c[1])*side>0: break
                else: raise Exception
                mem.append((i-1,j-1,b,(F(i,n),t/n,F(1))))
    verify(P,Q,B,mem,1)
def lens(m):
    be=F(1,8*m**3); r=[None]+[1+F(k,m)+F(1,1000*m) for k in range(1,m)]
    c=[F(0)]
    for k in range(1,m): c.append(c[-1]+be*r[k])
    phi=lambda x:min(-k*be*x+c[k] for k in range(m))
    l1=phi(F(2))-phi(F(1)); l0=phi(F(1))-l1
    f=lambda x:phi(x)-l1*x-l0
    d=math.sqrt(m*float(be)/2)
    def unit(a):
        t=F(math.tan(a/2)).limit_denominator(10**13); return ((1-t*t)/(1+t*t),2*t/(1+t*t)),2*math.atan(float(t))
    th=[(j-(m-1)/2)*3*d for j in range(m)]
    U=[unit(t) for t in th]
    B=[(-u[0]+l1,-u[1],l0) for u,_ in U]; Q=[(-k*be,F(0),c[k]) for k in range(m)]
    P=[];mem=[];ends=[F(1)]+r[1:]+[F(2)]
    for j in range(m):
        for k in range(m):
            x=(ends[k]+ends[k+1])/2; q=lambda z:f(z)/z
            up=q(ends[k+1])>q(ends[k]); qq=float(q(x)); T=U[j][1]
            g=lambda s:2*math.sin(s/2)**2/math.cos(T+s)-qq
            lo,hi=(0,1.4*d) if up else (0,-1.4*d)
            for _ in range(80):
                mid=(lo+hi)/2
                if g(mid)<0: lo=mid
                else: hi=mid
            u,_=unit(T+lo); P.append((-u[0],-u[1],F(0)))
            # y=(R u,1): -R - k be R u0 + c_k = R(B0 u0 + B1 u1)+l0
            R=(c[k]-l0)/(1+k*be*u[0]+B[j][0]*u[0]+B[j][1]*u[1])
            mem.append((len(P)-1,k,j,(R*u[0],R*u[1],F(1))))
    verify(P,Q,B,mem,-1)
for n,rh in((100,5),(256,8),(400,10)): L46(n,rh)
for m in(3,5,8,12): lens(m)
