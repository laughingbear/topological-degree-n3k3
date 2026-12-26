from ex import *
def grid(n,rho,gap,seed=1):
    rnd=random.Random(seed)
    P=[(Q(i,n),Q(0),Q(-i*i,2*n*n)) for i in range(1,n+1)]
    Pf=[(Q(0),Q(i,n),Q(-i*i,2*n*n)) for i in range(1,n+1)]
    B=[];c=[]
    x=rho+Q(31,10)
    while x<=n-rho-2: c.append(x); x+=2*rho+gap
    for x in c:
        for y in c:
            X=x+Q(rnd.randint(1,997),100003);Y=y+Q(rnd.randint(1,997),100003)
            B.append((X/n,Y/n,(rho*rho-X*X-Y*Y)/(2*n*n)))
    return P,Pf,B
def lens(m):
    be=1/Q(8*m**3)
    r=[None]+[1+Q(k,m)+Q(1,1000+k) for k in range(1,m)]
    c=[Q(0)]
    for k in range(1,m): c.append(c[-1]+be*r[k])
    phi=lambda x:min(-k*be*x+c[k] for k in range(m))
    l1=phi(Q(2))-phi(Q(1)); l0=phi(Q(1))-l1
    f=lambda x:phi(x)-l1*x-l0
    d=1/(4*m)
    def circ(t): 
        u=Q(round(math.tan(t/2)*10**12),10**12); return ((1-u*u)/(1+u*u),2*u/(1+u*u))
    th=[(j-(m-1)/2)*3*d+0.0137*d for j in range(m)]
    B=[];P=[]
    kn=[Q(1)]+r[1:]+[Q(2)]
    for j in range(m):
        u=circ(th[j]); B.append((u[0]-l1,u[1],-l0))
        t=math.atan2(float(u[1]),float(u[0]))
        for k in range(m):
            x=(kn[k]+kn[k+1])/2; q=float(f(x)/x)
            rising=float(f(kn[k+1])/kn[k+1])>float(f(kn[k])/kn[k])
            lo,hi=0.0,1.5*d; s=1 if rising else -1
            for _ in range(80):
                mid=(lo+hi)/2
                if (1-math.cos(mid))/math.cos(t+s*mid)<q: lo=mid
                else: hi=mid
            v=circ(t+s*lo); P.append((v[0],v[1],Q(0)))
    Pf=[(k*be,Q(0),-c[k]) for k in range(m)]
    return P,Pf,B
if __name__=="__main__":
    for n,rho in((36,3),(64,4),(100,5)):
        P,Pf,B=grid(n,Q(rho),Q(41,10)); report(f"grid n={n}",P,Pf,B)
    # packed tighter: touching/overlapping discs
    P,Pf,B=grid(64,Q(4),Q(-1,2)); report("grid 64 overlapping discs",P,Pf,B)
    for m in(4,6,8):
        P,Pf,B=lens(m)
        f1=lambda v:(v[1],v[0],v[2]); f2=lambda v:(v[2],v[0],v[1])
        # general tiny move of the non-flat points only for first coords
        rnd=random.Random(5)
        def mv(v): return (v[0]+Q(rnd.randint(-999,999),10**15),v[1],v[2])
        st=report(f"lens m={m} flat=small set",[f1(v) for v in P],[f1(v) for v in Pf],[f1(v) for v in B])
        print('   distinct edges',len({x[:3] for x in st['members']}))
        st=report(f"lens m={m} flat=m^2 set",[mv(f2(v)) for v in Pf],[f2(v) for v in P],[f2(v) for v in B])
