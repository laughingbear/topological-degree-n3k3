import numpy as np, random, itertools, collections, time, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1); random.seed(1)
def mk(n,m,h,mode,shift):
    if mode==0: P,Q,W=[rng.normal(size=(k,3)) for k in (n,m,h)]
    else:  # tangent planes, many cells. min over concave parabolas; w tangent to a roof from below side
        def T(k,s): 
            g=rng.normal(size=(k,2))*1.5; return np.c_[g,s*(g**2).sum(1)/2]
        P,Q=T(n,1),T(m,1); W=T(h,1)
        W[:,2]/=2; W[:,2]+=rng.normal()*.3
    P=P.copy();P[:,0]+=shift; return P,Q,W
def gam(P,Q,W,y):
    # f+g-w_x increasing in v1; root = max over p,q; Gamma=min over x
    y=np.atleast_1d(y); A=(P[:,None,None,0]+Q[None,:,None,0]-W[None,None,:,0])
    B=(P[:,None,None,1]+Q[None,:,None,1]-W[None,None,:,1]);C=(P[:,None,None,2]+Q[None,:,None,2]-W[None,None,:,2])
    r=-(B[...,None]*y+C[...,None])/A[...,None]
    n,m,h,Y=r.shape; r=r.reshape(n*m,h,Y); k=r.max(0); x=k.argmin(0); v=k.min(0)
    f=np.outer(P[:,0],v)+np.outer(P[:,1],y)+P[:,2:3]; g=np.outer(Q[:,0],v)+np.outer(Q[:,1],y)+Q[:,2:3]
    return v,f.argmin(0),g.argmin(0),x
stat=collections.Counter(); mxr=0; marc=0; worst=-9
t0=time.time()
while time.time()-t0<150:
    n,m,h=rng.integers(3,8,3); mode=rng.integers(0,2)
    P,Q,W=mk(n,m,h,mode,0); d=P[:,0].min()+Q[:,0].min()-W[:,0].max(); P[:,0]+=-d+rng.exponential()*.3+.01
    Y=np.tan(np.linspace(-1.55,1.55,3000)); v,p,q,x=gam(P,Q,W,Y)
    arcs=1+int((np.diff(x)!=0).sum()); marc=max(marc,arcs/(2*h-1)); assert arcs<=2*h-1,(arcs,h); stat['cfg']+=1
    ev=[]
    for c in range(len(Y)-1):
        for t,s in (('a',p),('b',q)):
            if s[c]!=s[c+1]:
                lo,hi=Y[c],Y[c+1]
                for _ in range(50):
                    mid=(lo+hi)/2; z=gam(P,Q,W,mid); w=(z[1] if t=='a' else z[2])[0]
                    if w==s[c]: lo=mid
                    else: hi=mid; 
                zz=gam(P,Q,W,hi); other=(zz[1] if t=='a' else zz[2])[0]
                ev.append((hi,t,tuple(sorted((int(s[c]),int(other)))),zz[0][0]))
    ev.sort()
    fw={e[2] for e in ev if e[1]=='a'}; gw={e[2] for e in ev if e[1]=='b'}
    for A in fw:
        for B in gw:
            w=[e[1] for e in ev if (e[1]=='a' and e[2]==A) or (e[1]=='b' and e[2]==B)]
            r=1+sum(w[i]!=w[i+1] for i in range(len(w)-1)); mxr=max(mxr,r); stat['wallpairs']+=1; assert r<=10
    # Lemma 1*: a,a' on W, b any curve point between, q its g-cell, b east of W
    for A in fw:
        ya=[e[0] for e in ev if e[1]=='a' and e[2]==A]
        if len(ya)<2: continue
        D=P[A[0]]-P[A[1]]
        if abs(D[0])<1e-6: continue
        I=np.where((Y>ya[0]+1e-6)&(Y<ya[-1]-1e-6))[0]
        for i in I[::7]:
            c=-(D[1]*Y[i]+D[2])/D[0]
            if v[i]<=c+1e-7: 
                stat['west']+=1
                val=max((P[A[0]]+Q[q[i]]-W[y])@np.array([c,Y[i],1]) for y in range(h)); stat['west_viol']+=val>1e-9; continue
            val=max((P[A[0]]+Q[q[i]]-W[y])@np.array([c,Y[i],1]) for y in range(h)); worst=max(worst,val); stat['L1']+=1
            assert val<1e-9,(val)
print(dict(stat),'max runs',mxr,'max arcs/(2h-1)',marc,'largest value L1*',worst)
# Theorem 9 block step, all three kinds
chk=0; maxdist=0
for _ in range(400):
    n=random.randint(20,120); sc=random.choice([1,1,3]); a=sorted(random.gauss(0,1)**sc for _ in range(n)); b=sorted(random.gauss(0,1) for _ in range(n)); d=sorted(random.gauss(0,1.4) for _ in range(n))
    for _ in range(60):
        i,j=random.randrange(n),random.randrange(n); X=[l for l in range(n) if d[l]<a[i]+b[j]]
        if not X: continue
        l=X[-1-min(len(X)-1,int(random.expovariate(.08)))]; s=a[i]+b[j]-d[l]
        Dp=sum(a[i]-s<t<a[i] for t in a);Dq=sum(b[j]-s<t<b[j] for t in b);Dx=sum(d[l]<t<d[l]+s for t in d); D=max(Dp,Dq,Dx)
        if D<2: continue
        K=2**(D.bit_length()-1); k=max(1,K//2)
        def go(lst1,lst2,u,w,Bl,ok):
            global chk,maxdist
            L=sorted([(t,0) for t in lst1]+[(t,1) for t in lst2]); iu=L.index((u,0)); iw=L.index((w,1)); r=iu-iw-1
            assert iu>iw and r<=4*K; R=1 if r<1 else 2**(r.bit_length()-1); sz=max(1,R//4); cu,cw=iu//sz,iw//sz; assert cu>cw; maxdist=max(maxdist,cu-cw)
            for t in L[cu*sz:(cu+1)*sz]:
                for y in L[cw*sz:(cw+1)*sz]:
                    if t[1]==0 and y[1]==1:
                        for z in Bl: assert ok(t[0],y[0],z)
            chk+=1
        if D==Dp:
            B=a[i//k*k:i//k*k+k]; th=B[0]; go(b,[t-th for t in d],b[j],d[l]-th,B,lambda t,y,z:z+t-(y+th)>-1e-12)
        if D==Dx:
            B=d[l//k*k:l//k*k+k]; th=B[-1]; go(a,[th-t for t in b],a[i],th-b[j],B,lambda t,y,z:t+(th-y)-z>-1e-12)
print('Thm9 block step ok',chk,'max piece distance',maxdist)
# transfer, six cases, sharp form: k elements each side in window I => >=k-2L-2 of v's group each side within |I|
chk=0; mins=99
for _ in range(300):
    n=random.randint(60,120); ph=random.choice([0,1]); warp=lambda t:t+ph*8*np.sin(t/9.)
    N=[2*n]; 
    a=[i+random.uniform(-.8,.8) for i in range(n)]; b=[i+random.uniform(-.8,.8) for i in range(n)]
    d=[i-random.uniform(1.7,4) for i in range(2*n)]; pa=random.uniform(.6,1)
    M={(i,j):i+j for i in range(n) for j in range(n) if a[i]+b[j]>d[i+j] and random.random()<pa}
    val=[a,b,d]; mem=[(i,j,x) for (i,j),x in M.items()]
    sv=lambda m:a[m[0]]+b[m[1]]-d[m[2]]
    import bisect
    S=[sorted(t) for t in val]
    def cnt(t,lo,hi): return max(0,bisect.bisect_left(t,hi)-bisect.bisect_right(t,lo))
    L=0
    for m in mem:
        s=sv(m); L=max(L,cnt(S[0],a[m[0]]-s,a[m[0]]),cnt(S[1],b[m[1]]-s,b[m[1]]),cnt(S[2],d[m[2]],d[m[2]]+s))
    for u,v in itertools.permutations(range(3),2):
        fx=3-u-v; by=collections.defaultdict(list)
        for m in mem: by[m[fx]].append(m)
        for m in random.sample(mem,15):
            c=val[u][m[u]]; Tl=random.uniform(10,40); lo=c-random.uniform(.2,.8)*Tl; hi=lo+Tl
            ms=[t for t in by[m[fx]] if lo<=val[u][t[u]]<=hi]; k=min(sum(val[u][t[u]]<c for t in ms),sum(val[u][t[u]]>c for t in ms))
            if k<L+1: continue
            us=[val[u][t[u]] for t in ms]; I=max(us)-min(us); assert sv(m)<=I
            vv=val[v][m[v]]; be=sum(vv-I<=t<vv for t in val[v]); ab=sum(vv<t<=vv+I for t in val[v]); assert min(be,ab)>=k-2*L-2; chk+=1; mins=min(mins,min(be,ab)-(k-2*L-2))
print('transfer ok',chk,'min slack',mins)
