# B515 floating test of Lemma 7: linear families picked from Gamma; own corner labels, own ties
import numpy as np,sys,time
from collections import Counter
rng=np.random.default_rng(int(sys.argv[1]));EPS=float(sys.argv[2]);T=float(sys.argv[3]);t0=time.time()
X=np.linspace(-4,4,801);st=Counter();mxg=mxb=mxgc=0;worst=0;mxarc=-99
ev=lambda M,Y:M[:,0,None]*X+M[:,1,None]*Y+M[:,2,None]
def bis(f): # f increasing in Y
    l=np.full(X.shape,-5000.);h=-l
    for _ in range(60):
        m=(l+h)/2;g=f(m)>0;h=np.where(g,m,h);l=np.where(g,l,m)
    return (l+h)/2
while time.time()-t0<T:
    n=int(rng.integers(8,17));nx=int(rng.integers(3,9));a2=rng.uniform(-EPS,EPS,n);b1=rng.uniform(-EPS,EPS,n)
    def par(lo,hi,s):
        t=np.sort(rng.uniform(-3,3,n));return np.c_[-2*t*s,rng.uniform(lo,hi,n),t*t*s+rng.normal(size=n)*.05]
    p=par(-.2,.8,1);q=par(-.2,.8,1);w=par(-1.6,-.3,rng.choice([.05,.1,.3,1,2]))[rng.permutation(n)[:nx]]
    # DIR: L_abx=A p+B q-w, (1,1)=A(1,a2)+B(b1,1)
    d=1-np.outer(a2,b1);A=(1-b1)[None]/d;B=(1-a2)[:,None]/d
    if (A*p[:,1][:,None]+B*q[:,1][None]).min()-w[:,1].max()<=.02: st['noDIR']+=1;continue
    def corner(Y):
        P=ev(p,Y);Q=ev(q,Y);y1=y2=np.zeros_like(X)
        for _ in range(40): y1=(-P-a2[:,None]*y2).max(0);y2=(-Q-b1[:,None]*y1).max(0)
        return y1,y2,P,Q
    def G(Y):
        y1,y2,_,_=corner(Y);return (-(ev(w,Y)+y1+y2)).max(0)
    Y=bis(G);y1,y2,P,Q=corner(Y);la=(-P-a2[:,None]*y2).argmax(0);lb=(-Q-b1[:,None]*y1).argmax(0);lx=(-ev(w,Y)).argmax(0)
    arcs=1+int((np.diff(lx)!=0).sum());mxarc=max(mxarc,arcs-(2*nx-1));slot=np.r_[0,np.cumsum(np.diff(lx)!=0)]
    om=-w;be=q/(1-b1)[:,None];mu=1/(1-b1)
    s=be[:,1][:,None]+np.outer(mu,om[:,1]);lt=(s[:,None]>s[None]+1e-6).all(2) # lt[b,M]: b<M
    W=lambda Y:ev(om,Y).max(0);tie={}
    def gt(b,M):
        if (b,M) not in tie: tie[b,M]=bis(lambda Y:(ev(be[b:b+1],Y)-ev(be[M:M+1],Y))[0]+(mu[b]-mu[M])*W(Y))
        return tie[b,M]
    lab=np.c_[la,lb,lx];run=[]
    i=0
    while i<len(X):
        j=i
        while j+1<len(X) and (lab[j+1]==lab[i]).all():j+=1
        run.append((i+j)//2);i=j+1
    for rep in range(1):
        fam=[];used=set()
        for i in rng.permutation(run):
            a,b,x=map(int,lab[i]);k={('ab',a,b),('ax',a,x),('bx',b,x)}
            
            used|=k;fam.append((int(slot[i]),int(i),a,b))
        Gs=set();Bs=set();Cs=set();S={}
        for f in fam:S.setdefault(f[0],[]).append(f)
        for k,L in S.items():
            for (_,iz,a,bb) in L:
                for (_,_,_,M) in L:
                    if M==bb or not lt[M,bb]:continue
                    for (_,_,_,b0) in L:
                        if b0==M or not lt[b0,M]:continue
                        g=gt(b0,M)[iz]<=gt(M,bb)[iz]+1e-9
                        ok=b1[b0]<=b1[M]
                        if not g: Bs.add((k,b0,M,bb))
                        elif ok: Gs.add((k,a,M,b0))
                        else: Cs.add((k,a,M,b0))
        good=Counter(t[1:] for t in Gs);bad=Counter(t[1:] for t in Bs);goodc=Counter(t[1:] for t in Cs)
        st['fam']+=1;st['trip']+=sum(good.values())+sum(bad.values());st['bad']+=sum(bad.values());st['members']+=len(fam)
        mxg=max([mxg]+list(good.values()));mxb=max([mxb]+list(bad.values()));mxgc=max([mxgc]+list(goodc.values()))
print('eps',EPS,dict(st),'max arcs-(2n-1)',mxarc,'max slots good',mxg,'bad',mxb,'| good with b1 falling (no claim)',mxgc)
