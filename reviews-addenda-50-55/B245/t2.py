from ex import *
def rq(r,s=1000): return Q(r,s)
def gen(seed,a,a1,N,kind,lamf=None,rad=None):
    rnd=random.Random(seed); U=lambda s=1.0:Q(int(rnd.uniform(-s,s)*10**9),10**9)
    if kind=='sphere':
        def sp():
            while 1:
                v=[rnd.gauss(0,1) for _ in range(3)]; n=math.sqrt(sum(x*x for x in v)); return tuple(Q(int(x/n*10**6),10**6) for x in v)
        P=[sp() for _ in range(a)]
        an=[rnd.uniform(0,2*math.pi) for _ in range(a1)]
        Pf=[(Q(0),Q(int(math.cos(t)*10**6),10**6),Q(int(math.sin(t)*10**6),10**6)) for t in an]
    if kind=='para': # P on a full paraboloid, 2-dim cells
        P=[]
        for _ in range(a):
            x,y=U(),U(); P.append((x,y,-(x*x+y*y)/2))
        Pf=[(Q(0),Q(2*i-a1,a1),-Q(2*i-a1,a1)**2/2) for i in range(a1)]
    if kind=='skew': # columns that are strongly tilted / curved out of plane
        P=[]
        for i in range(a):
            x=Q(2*i-a,a)+U(.001); y=U(.3); P.append((x,y,-(x*x+y*y)/2))
        Pf=[(Q(0),Q(2*i-a1,a1),-Q(2*i-a1,a1)**2/2) for i in range(a1)]
    lam=[lamf(rnd,i) for i in range(a)] if lamf else [Q(1)]*a
    def top(z):
        hq=max(range(a1),key=lambda j:sum(s*t for s,t in zip(z,Pf[j])));hv=sum(s*t for s,t in zip(z,Pf[hq]))
        i=max(range(a),key=lambda i:sum(s*t for s,t in zip(z,P[i]))+lam[i]*hv)
        return z,tuple(P[i][k]+lam[i]*Pf[hq][k] for k in range(3))
    B=[]; rad=rad or .8/math.sqrt(N)
    g=int(math.sqrt(N))
    for k in range(N):
        c=((k%g+.5)/g*1.8-.9+rnd.uniform(-.1,.1)/g,(k//g+.5)/g*1.8-.9+rnd.uniform(-.1,.1)/g)
        ch=1 if kind!='sphere' or rnd.random()<.5 else -1
        V=[]
        for _ in range(12):
            t=rnd.uniform(0,6.283); V.append(top((Q(int((c[0]+rad*math.cos(t))*10**4),10**4),Q(int((c[1]+rad*math.sin(t))*10**4),10**4),Q(ch))))
        av=[sum(v[k] for _,v in V)/len(V) for k in range(3)]
        gp=sorted(sum(zz*(vv-aa) for zz,vv,aa in zip(z,v,av)) for z,v in V); lift=gp[len(gp)*2//3]
        av[2]+=ch*lift
        B.append((av[0]+U(1e-5),av[1]+U(1e-5),av[2]))
    # shift P first coords generically
    P=[(v[0]+U(1e-5),v[1],v[2]) for v in P]
    return P,Pf,B,lam
def r5(P,Pf,B,lam,st,mode,rnd):
    """mode '+': a=(1,a2,p), b=(0,1,q), x=(1,t,w), hubs x, lam=t-a2.  mode '-': x=(1,-s,u) cells, hubs a=(1,a2,p), lam=s+a2"""
    dot=lambda y,v:sum(s*t for s,t in zip(y,v))
    if mode=='+':
        t=max(lam)+Q(1,7); C=[(Q(1),t-l)+tuple(v) for v,l in zip(P,lam)]; H=[(Q(1),t)+tuple(v) for v in B]
    else:
        a2=min(lam)/9; C=[(Q(1),-(l-a2))+tuple(v) for v,l in zip(P,lam)]; H=[(Q(1),a2)+tuple(v) for v in B]
    R=[(Q(0),Q(1))+tuple(v) for v in Pf]
    bad=0
    for (i,j,k,z,*_) in st['members']:
        h=dot(z,Pf[j]); y1=-(C[i][1]*h-dot(z,P[i])); y=(y1,h)+tuple(-x for x in z)
        for G,e in((C,i),(R,j),(H,k)):
            for n,v in enumerate(G):
                d=dot(y,v)
                if (d!=0) if n==e else (d<=0): bad+=1
    return bad,len(st['members'])
if __name__=="__main__":
    part=sys.argv[1]
    if part=='A':
        for kind in('sphere','para','skew'):
            for sd in range(3):
                n=[(16,16,16),(30,20,16),(36,30,25)][sd]
                P,Pf,B,l=gen(sd,*n,kind); report(f"{kind} {sd}",P,Pf,B)
    if part=='B':
        T=[('2 values',lambda r,i:Q(1)+Q(i%2,100)),('2 values big',lambda r,i:Q(1)+Q(i%2,3)),('many',lambda r,i:Q(1)+Q(r.randint(0,300),1000)),('small many',lambda r,i:Q(1)+Q(r.randint(0,999),30000)),
           ('scales',lambda r,i:Q(10)**r.randint(-3,2)*Q(r.randint(10,20),10))]
        for nm,lf in T:
            for kind in('sphere','para','skew'):
                P,Pf,B,l=gen(3,24,18,16,kind,lf); st=report(f"BENT {nm} {kind}",P,Pf,B,l)
                print("    R^5 check wrong/edges: +",r5(P,Pf,B,l,st,'+',None)," -",r5(P,Pf,B,l,st,'-',None),flush=True)
    if part=='C':
        # control: P' not flat. Everything independent of height; one line, exact
        a=20
        K1=[(Q(i),Q(-i*i,2)) for i in range(a)]           # P: slope, height
        D=-a//2; K2=[(Q(0),Q(0)),(Q(D),-Q(10**4))]        # P'
        # cell of p'_2: far left
        s=[(x+K2[1][0],y+K2[1][1]) for x,y in K1]
        ends=[];tot=0
        val=lambda x:max(u*x+v for u in [0] for v in [0]) 
        allS=[(p[0]+q[0],p[1]+q[1],i,j) for i,p in enumerate(K1) for j,q in enumerate(K2)]
        K=lambda x:max((u*x+v,i,j) for u,v,i,j in allS)
        cnt=0
        # breakpoints of K1 at x=i+1/2 (i=0..a-2); p'_2 wins iff D x-10^4>0 i.e. x< -1000: shift P so its walls lie there
        K1=[(Q(i),Q(-i*i,2)+Q(2000*i)) for i in range(a)]
        allS=[(p[0]+q[0],p[1]+q[1],i,j) for i,p in enumerate(K1) for j,q in enumerate(K2)]
        hubs=[]
        for i in range(a-1):
            x=-2000+i+Q(1,2); kv=K(x); hubs.append((Q(i+D)+Q(1,2),kv[0]+Q(1,20)-x*(Q(i+D)+Q(1,2))))
        naive=0; ms=[]
        for n,(u,v) in enumerate(hubs):
            i=n; x=-2000+i+Q(1,2)
            # right end in cell i+1 of p'_2: b-K = 1/20 - (z)/2
            z=x+Q(1,10); kv=K(z); assert kv[0]==u*z+v and kv[1]==i+1 and kv[2]==1
            assert all(uu*z+vv<kv[0] for m,(uu,vv) in enumerate(hubs) if m!=n)
            m=sum(1 for w,_ in K1 if w<u); c=i+2; ms.append(m); naive+=abs(c-m)
        print(f"control nonflat P': one line, one P'-cell, a={a}: {len(hubs)} right ends, sum of reaches with m(b)=#(alpha<b1): {naive} > a; equal m values: {len(ms)-len(set(ms))}")
