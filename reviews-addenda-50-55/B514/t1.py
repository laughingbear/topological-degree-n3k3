# equal ratios c=(1,1), both bends free: labels read off W on Gamma; three-level statement on W. floating
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1])); EPS=float(sys.argv[2]); T=float(sys.argv[3]); t0=time.time()
XS=np.linspace(-3,3,61); nc=lab=labbad=conf=cfg=ctrl=0
while time.time()-t0<T:
    n=int(rng.integers(3,7)); A2=rng.uniform(-EPS,EPS,n);B1=rng.uniform(-EPS,EPS,n)
    P,Q,W=[rng.normal(size=(n,3)) for _ in range(3)]
    t=rng.uniform(-2,2,n); Q[:,0]=-2*t; Q[:,2]=t*t; t=rng.uniform(-2,2,n); P[:,0]=-2*t; P[:,2]=t*t
    P[:,1]=rng.uniform(-.3,1,n);Q[:,1]=rng.uniform(-.3,1,n);W[:,1]=rng.uniform(-1.5,.2,n)
    om=-W  # hub: y1+y2 >= om_k(v)
    al=-P/(1-A2)[:,None]; ka=-A2/(1-A2); be=Q/(1-B1)[:,None]; mu=1/(1-B1)
    # y1 >= al+ka*W', y1 <= be+mu*W' on y1+y2=W'. DIR: slope of be-al+(mu-ka)*om_k >0
    sl=be[None,:,None,1]-al[:,None,None,1]+(mu[None,:,None]-ka[:,None,None])*om[None,None,:,1]
    if sl.min()<=.02: continue
    ev=lambda M,X,Y: M[...,0,None]*X+M[...,1,None]*Y+M[...,2,None]
    # levels: M above b0 iff be+mu*om smaller slope for every hub
    sb=be[:,None,1]+mu[:,None]*om[None,:,1]
    G=lambda X,Y:((ev(al,X,Y)+ka[:,None]*ev(om,X,Y).max(0)).max(0)-(ev(be,X,Y)+mu[:,None]*ev(om,X,Y).max(0)).min(0))
    lo=np.full(XS.shape,-3000.);hi=-lo
    for _ in range(60):
        m=(lo+hi)/2; g=G(XS,m)<0; hi=np.where(g,m,hi);lo=np.where(g,lo,m)
    Wm=ev(om,XS,hi).max(0); ia=(ev(al,XS,hi)+ka[:,None]*Wm).argmax(0); ib=(ev(be,XS,hi)+mu[:,None]*Wm).argmin(0)
    # independent labels by the corner
    p=ev(P,XS,hi);q=ev(Q,XS,hi);y1=y2=np.zeros_like(XS)
    for _ in range(60): y1=(-p-A2[:,None]*y2).max(0); y2=(-q-B1[:,None]*y1).max(0)
    ja=(-p-A2[:,None]*y2).argmax(0); jb=(-q-B1[:,None]*y1).argmax(0)
    lab+=len(XS); labbad+=int((ia!=ja).sum()+(ib!=jb).sum()); nc+=1
    def top(f): # highest Y with f<=0 (f increasing in Y)
        l=np.full(XS.shape,-3000.);h=-l
        for _ in range(55):
            m=(l+h)/2; g=f(XS,m)>0; h=np.where(g,m,h);l=np.where(g,l,m)
        return l
    WW=lambda X,Y:ev(om,X,Y).max(0)
    for M in range(n):
        for b0 in range(n):
            if b0==M or not (sb[M]<sb[b0]-1e-3).all(): continue
            us=np.where(ib==b0)[0]
            if len(us)==0: continue
            tie=top(lambda X,Y:(ev(be[b0:b0+1],X,Y)-ev(be[M:M+1],X,Y))[0]+(mu[b0]-mu[M])*WW(X,Y)) # b0 better below tie
            for a in range(n):
                g=top(lambda X,Y:(ev(be[M:M+1],X,Y)-ev(al[a:a+1],X,Y))[0]+(mu[M]-ka[a])*WW(X,Y)) # T_aM>0 below g
                ok=g>tie+1e-6  # exists c with T_aM>0 and M better than b0
                for u in us:
                    L=np.where(ok[:u])[0];R=np.where(ok[u+1:])[0]+u+1
                    if len(L) and len(R):
                        if B1[b0]<=B1[M]: conf+=len(L)*len(R)
                        else: ctrl+=len(L)*len(R)
                    cfg+=1
print("eps",EPS,"cases",nc,"Gamma points",lab,"label mismatches",labbad,"| (a,M,b0,u) tried",cfg,"| forbidden three-level patterns with b1(b0)<=b1(M):",conf,"; with b1(b0)>b1(M) (allowed):",ctrl)
