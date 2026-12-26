# two-level example of breaker-S (ex.py), frame y-step = eps. def_e and lens counts
import numpy as np
rng=np.random.default_rng(3)
def lens(u,v,W,d):
    a=u-W;b=v-W;c=np.abs(a[:,0]*b[:,1]-a[:,1]*b[:,0]);t=np.arctan2(c,(a*b).sum(1))
    r=np.minimum(np.hypot(*a.T),np.hypot(*b.T))
    return int(((t>d)&(r>1e-12)).sum())
for k in (10,20,40,80):
    n=k*k;lam=4**(1/k);b0,b1=np.divmod(np.arange(n),k)
    P=np.c_[lam**(b0-k/2),b1-k/2.]          # y in units of eps
    smp=[]
    while len(smp)<400:
        r=rng.integers(k);l=rng.integers(k);u=rng.random();b=rng.integers(n);s=lam**(r-k/2)
        d0=b0[b]+r-k//2;y=int(np.floor(l-k/2+u+s*(b1[b]-k/2)+k/2))
        if 0<=d0<k and 0<=y<k: smp.append((s,l-k/2+u,b,d0*k+y))
    out=[]
    for name,e in (('x',(1,0)),('x+1e-5y',(1,1e-5)),('y+kx',(k,1.)),('y-kx',(-k,1.)),('y+x',(1,1.))):
        e=np.array(e,float);D=[]
        for s,A,b,x in smp:
            im=s*P+[0,A];w=im@e;hu=P@e;lo,hi=sorted((w[b],P[x]@e));t=1e-9*(abs(lo)+abs(hi)+1)
            D.append(max(((w>lo+t)&(w<hi-t)).sum(),((hu>lo+t)&(hu<hi-t)).sum()))
        D=np.array(D);out.append('%s: med %d, share>3 %.2f, share>10 %.2f'%(name,np.median(D),(D>3).mean(),(D>10).mean()))
    print('n',n,' | '.join(out))
    for nm,eps in (('1e-5',1e-5),('1/k',1/k),('4/k',4/k),('1/sqrt k',k**-.5),('1',1.)):
        F=np.array([1,eps]);L=np.array([lens((s*P[b]+[0,A])*F,P[x]*F,(s*P+[0,A])*F,.3) for s,A,b,x in smp])
        print('   lens(delta=.3) eps=%s: median %d, 90%% %d'%(nm,np.median(L),np.quantile(L,.9)))
