import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); 
stat=dict(R=0,Rbad=0,Rctl=0,Rctlbad=0,H=0,Hbad=0,Hctl=0,Hctlbad=0,maxruns=0,dir=0,arcs=0)
def run(n,mode,ctl=False):
    # affine: g1*s+g2*y+c ; e=(0,1)
    tang=lambda k:np.stack([-2*k,np.zeros(len(k)),k**2],1)
    if mode==0:
        P=rng.normal(size=(n,3)); Q=rng.normal(size=(n,3)); 
    else:
        P=tang(rng.uniform(-2,2,n))+np.c_[rng.normal(size=(n,2))*.5,rng.normal(size=n)*.05]
        Q=tang(rng.uniform(-2,2,n))+np.c_[rng.normal(size=(n,2))*.5,rng.normal(size=n)*.05]
    t=np.exp(rng.normal(size=n)*1.0)
    W=np.c_[rng.normal(size=n)*2, np.zeros(n), rng.normal(size=n)*.3-1]
    if mode==1: # hubs near-critical: w tangent to envelope-ish
        k=rng.uniform(-2,2,n); W=np.c_[-2*k*(1+t),np.zeros(n),(1+t)*k**2+rng.normal(size=n)*.02]
    lo=(P[:,1].min()+np.minimum(t*Q[:,1].min(),t*Q[:,1].min()))
    W[:,1]=lo-np.exp(rng.normal(size=n)*1.0)*.3   # DIR for all triples
    if ctl: W[:,1]=rng.normal(size=n)
    S=np.linspace(-3,3,1500)
    A=lambda L,s,y:(L[:,0][:,None]*s+L[:,1][:,None]*y+L[:,2][:,None])
    lo_=np.full(len(S),-1e4);hi=np.full(len(S),1e4)
    def F(y):
        f=A(P,S,y).min(0);g=A(Q,S,y).min(0)
        return f+t[:,None]*g-A(W,S,y)
    if ctl:
        # leftmost sign change unavailable: bisection picks some zero
        pass
    for _ in range(70):
        m=(lo_+hi)/2; v=F(m).max(0)>0; hi=np.where(v,m,hi); lo_=np.where(v,lo_,m)
    y=(lo_+hi)/2; ok=np.abs(y)<9e3
    X=F(y).argmax(0); Pi=A(P,S,y).argmin(0); Qi=A(Q,S,y).argmin(0)
    pre='ctl' if ctl else ''
    stat['arcs']=max(stat['arcs'],int((np.diff(X)!=0).sum()+1))
    def cell(L,i,s):
        # y-interval where i is min on vertical line s
        d=np.delete(L,i,0)-L[i]; a=d[:,1]; b=d[:,0]*s+d[:,2]
        l=max([-np.inf]+list((-b/a)[a>0])); h=min([np.inf]+list((-b/a)[a<0])); return l,h
    for L,I in ((P,Pi),(Q,Qi)):
        for _ in range(1500):
            x=X[rng.integers(len(S))]; idx=np.flatnonzero((X==x)&ok)
            if len(idx)<2: continue
            a,b=np.sort(rng.choice(idx,2,replace=False))
            if b-a<2: continue
            u=rng.integers(a+1,b); 
            c1=cell(L,I[a],S[b]); c2=cell(L,I[b],S[a])
            if c1[0]>=c1[1] or c2[0]>=c2[1]: continue
            h1=cell(L,I[a],S[u])[1]; h2=cell(L,I[b],S[u])[1]
            stat['R'+pre]+=1; stat['R'+pre+'bad']+= bool(y[u]>max(h1,h2)+1e-6)
        ch=np.flatnonzero((np.diff(I)!=0)&ok[1:]&ok[:-1])
        seqs=[]
        for i in ch:
            d=L[I[i]]-L[I[i+1]]
            if abs(d[1])<1e-9: continue
            line=-(d[0]*S+d[2])/d[1]
            below=y<line-1e-6
            l=set(X[:i][below[:i]&ok[:i]]); r=set(X[i+2:][below[i+2:]&ok[i+2:]])
            stat['H'+pre]+=min(len(l),len(r)); stat['H'+pre+'bad']+=len(l&r)
    if not ctl:
        ev={}
        for nm,I in (('f',Pi),('g',Qi)):
            for i in np.flatnonzero(np.diff(I)!=0): ev.setdefault((nm,)+tuple(sorted((I[i],I[i+1]))),[]).append(i)
        fs=[(k,v) for k,v in ev.items() if k[0]=='f'];gs=[(k,v) for k,v in ev.items() if k[0]=='g']
        for _,v in fs:
            for _,w in gs:
                z=sorted([(i,0) for i in v]+[(i,1) for i in w]); 
                stat['maxruns']=max(stat['maxruns'],1+sum(z[j][1]!=z[j+1][1] for j in range(len(z)-1)))
for r in range(40):
    for mode in (0,1):
        n=int(rng.integers(4,16)); run(n,mode); 
        run(n,mode,True)
print(stat)
