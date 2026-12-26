# own test (float): Lemma 7 slot counts. For every (b0,M,b') count bad slots, every (a,M,b0) good slots; both sides (a by exchange)
import numpy as np, sys, time, collections
rng=np.random.default_rng(int(sys.argv[1])); EPS=float(sys.argv[2]); T=float(sys.argv[3]); t0=time.time()
st=collections.Counter(); mx=collections.Counter()
def side(lab,oth,val,oval,sgn,W,om,Xs,hub,slot,bend,tag):
    # val[i]=(c0 func(X,Y), mu): label=argmin of val+mu*W. oth: other-side label, separation T(o,b)= sep(o)-val(b)
    n=len(bend); (B,mu)=val;(A,ka)=oval
    sl=B[:,None,1]+mu[:,None]*om[None,:,1]            # slope along e per hub
    less=(sl[:,None,:]-sl[None,:,:]>1e-6).all(2)       # less[b0,M]: M takes over upward
    ev=lambda C,X,Y:C[0]*X+C[1]*Y+C[2]
    def tie(b0,M,X):                                    # height Y at which b0 and M tie
        lo=-1e5;hi=1e5
        for _ in range(70):
            m=(lo+hi)/2; w=(om@np.array([X,m,1.])).max()
            f=ev(B[b0]-B[M],X,m)+(mu[b0]-mu[M])*w
            if f>0: hi=m
            else: lo=m
        return lo
    fam=collections.defaultdict(dict)
    for i in rng.permutation(len(Xs)): fam[slot[i]].setdefault((lab[i],oth[i]),i)   # all occurrences, one point per (label,partner) per slot
    fam={k:list(d.values()) for k,d in fam.items()}
    bad=collections.defaultdict(set);good=collections.defaultdict(set);gc=collections.defaultdict(set);tot=0
    cache={}
    def tc(b0,M,i):
        if (b0,M,i) not in cache: cache[b0,M,i]=tie(b0,M,Xs[i])
        return cache[b0,M,i]
    for k,I in fam.items():
        for i0 in I:
            for iM in I:
                if not less[lab[i0],lab[iM]]: continue
                for i1 in I:
                    if not less[lab[iM],lab[i1]]: continue
                    b0,M,b1=lab[i0],lab[iM],lab[i1]
                    ok=tc(b0,M,i1)<=tc(M,b1,i1)
                    cond=bend[b0]<=bend[M]
                    if not ok: bad[b0,M,b1].add(k)
                    elif cond: good[oth[i1],M,b0].add(k)
                    else: gc[oth[i1],M,b0].add(k)
                    tot+=cond
    st[tag+' triples cond']+=tot
    for nme,c in(('bad',bad),('good',good),('good, bend falls',gc)):
        if c: mx[tag+' max slots '+nme]=max(mx[tag+' max slots '+nme],max(map(len,c.values())))
        st[tag+' n '+nme]+=sum(map(len,c.values()))
while time.time()-t0<T:
    n=int(rng.integers(5,12)); nh=int(rng.integers(4,14)); st['tries']+=1
    A2=rng.uniform(-EPS,EPS,n);B1=rng.uniform(-EPS,EPS,n)
    R=rng.uniform(.3,3)
    def tang(m,sc,ylo,yhi,s):
        t=np.sort(rng.uniform(-R,R,m)); q=np.zeros((m,3)); q[:,0]=-2*t*sc;q[:,2]=t*t*sc+rng.normal(size=m)*rng.choice([0,.02,.2]); q[:,1]=rng.uniform(ylo,yhi,m); return s*q
    z=10**rng.uniform(-3,0)
    f=lambda m:np.c_[rng.normal(size=m)*z,rng.uniform(.2,.2+z,m),rng.normal(size=m)*z*rng.choice([.3,1,3])]
    P=f(n);Q=f(n)
    om=tang(nh,rng.uniform(.1,2),0,rng.choice([.01,.3]),1); om*=[1,1,-1]; om[:,1]-=rng.uniform(-.1,.5)
    if rng.random()<.5: P[:,0]+=.3*rng.normal(); 
    om[:,2]+=1
    al=-P/(1-A2)[:,None];ka=-A2/(1-A2);be=Q/(1-B1)[:,None];mu=1/(1-B1)
    if (be[None,:,None,1]-al[:,None,None,1]+(mu[None,:,None]-ka[:,None,None])*om[None,None,:,1]).min()<=.05: continue
    Xs=np.sort(rng.uniform(-R*1.5,R*1.5,300)); one=np.ones_like(Xs)
    def allv(Y):
        V=np.stack([Xs,Y,one]); w=(om@V).max(0); return w,al@V+ka[:,None]*w,be@V+mu[:,None]*w
    lo=-1e5*one;hi=-lo
    for _ in range(70):
        m=(lo+hi)/2; w,s,u=allv(m); g=s.max(0)<u.min(0); hi=np.where(g,m,hi);lo=np.where(g,lo,m)
    w,s,u=allv(hi); V=np.stack([Xs,hi,one]); la=s.argmax(0);lb=u.argmin(0);hub=(om@V).argmax(0)
    slot=np.r_[0,np.cumsum(hub[1:]!=hub[:-1])]
    st['cases']+=1; mx['arcs-(2nh-1)']=max(mx.get('arcs-(2nh-1)',-99),slot[-1]+1-(2*nh-1)); mx['arcs']=max(mx['arcs'],slot[-1]+1)
    side(lb,la,(be,mu),(al,ka),1,w,om,Xs,hub,slot,B1,'b')
    # exchange: label a = argmin of -(al+ka W)
    side(la,lb,(-al,-ka),(-be,-mu),1,w,om,Xs,hub,slot,A2,'a')
print(EPS,dict(st),dict(mx))
