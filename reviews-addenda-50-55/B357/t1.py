import numpy as np, sys, time
rng=np.random.default_rng(5); t0=time.time()
# DIR data; Gamma: gamma(h)=min_x max_{p,q} root of p+t q-w at height h
maxruns=0; maxarc=0; l1=0; l1bad=0; l2=0;l2bad=0; ctrl=0;ctrlbad=0; nconf=0; arcviol=0; hist={}
while time.time()-t0<150:
    nconf+=1
    nP,nQ,nX=rng.integers(2,8,3); m3=rng.random()<.7
    mode=rng.integers(3)
    def g(n,lo,hi):
        sl=rng.normal(size=n)*np.exp(rng.normal(size=n)*(mode)); 
        k=rng.normal(size=n)*3
        # near-tangent to parabola half of the time
        c=(sl**2/4*rng.choice([1,-1]) + .1*rng.normal(size=n)) if rng.random()<.6 else k
        return np.c_[rng.uniform(lo,hi,n),sl,c]
    P=g(nP,-3,3);Q=g(nQ,-3,3);W=g(nX,-3,3); t=np.ones(nX) if m3 else np.exp(rng.normal(size=nX))
    # force DIR by shifting p slope (e.grad) - may be mixed signs individually
    mn=(P[:,None,None,0]+t[None,None,:]*Q[None,:,None,0]-W[None,None,:,0]).min()
    P[:,0]+= -mn+10**rng.uniform(-2,.5)
    h=np.tan(np.linspace(-1.55,1.55,6001))
    A=P[:,None,None,:]+t[None,None,:,None]*Q[None,:,None,:]-W[None,None,:,:]
    r=-(A[...,1][...,None]*h+A[...,2][...,None])/A[...,0][...,None]
    r=r.reshape(nP*nQ,nX,-1); pq=r.argmax(0); rr=r.max(0); x=rr.argmin(0); v=rr.min(0)
    pqs=pq[x,np.arange(len(h))]; p=pqs//nQ; q=pqs%nQ
    arcs=1+(np.diff(x)!=0).sum()
    if m3:
        maxarc=max(maxarc,arcs/(2*nX-1)); arcviol+=arcs>2*nX-1
    ev=[]
    for i in np.nonzero((np.diff(p)!=0)|(np.diff(q)!=0))[0]:
        if p[i]!=p[i+1] and q[i]!=q[i+1]: continue
        if p[i]!=p[i+1]: ev.append(('a',tuple(sorted((p[i],p[i+1])))))
        else: ev.append(('b',tuple(sorted((q[i],q[i+1])))))
    Fs={e[1] for e in ev if e[0]=='a'};Gs={e[1] for e in ev if e[0]=='b'}
    for f in Fs:
        for g_ in Gs:
            w=[e[0] for e in ev if e==('a',f) or e==('b',g_)]
            runs=1+sum(w[i]!=w[i+1] for i in range(len(w)-1)); hist[runs]=hist.get(runs,0)+1; maxruns=max(maxruns,runs)
    # Lemma 1*: wall p=p*, crossings by index; c on W at height of b
    for f in Fs:
        D=P[f[0]]-P[f[1]]
        if abs(D[0])<1e-6: continue
        idx=[i for i in range(len(h)-1) if {p[i],p[i+1]}==set(f)]
        if len(idx)<2: continue
        seg=np.arange(idx[0]+2,idx[-1]-1)
        if len(seg)==0: continue
        cw=-(D[1]*h[seg]+D[2])/D[0]; pp=P[f[0]]; east=v[seg]-cw
        pc=pp[0]*cw+pp[1]*h[seg]+pp[2]; Qb=Q[q[seg]]; qc=Qb[:,0]*cw+Qb[:,1]*h[seg]+Qb[:,2]
        val=(pc[:,None]+t*qc[:,None]-(W[:,0]*cw[:,None]+W[:,1]*h[seg][:,None]+W[:,2])).max(1)
        sc=1+abs(pc)+abs(qc)
        E=east>1e-6*sc; l1+=E.sum(); l1bad+=(val[E]>1e-7*sc[E]).sum()
        Ww=east<-1e-6*sc; ctrl+=Ww.sum(); ctrlbad+=(val[Ww]>1e-7*sc[Ww]).sum()
print("configs",nconf,"L1* pts",l1,"bad",l1bad,"west control",ctrl,ctrlbad,"max runs",maxruns,hist,"arcs/(2X-1) max",maxarc,"viol",arcviol)
