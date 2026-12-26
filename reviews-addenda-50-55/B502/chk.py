import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]))
# affine = (const, s-coef, y-coef); e=+y
def run(P,Q,t,W,S,ctrl=False):
    ev=lambda A,s,y:A[:,0,None]+A[:,1,None]*s+A[:,2,None]*y
    s=S;n=len(s)
    lo=np.full((len(t),n),-1e4);hi=-lo
    for _ in range(70):
        mid=(lo+hi)/2
        f=np.min(P[:,0][:,None,None]+P[:,1][:,None,None]*s+P[:,2][:,None,None]*mid,0)
        g=np.min(Q[:,0][:,None,None]+Q[:,1][:,None,None]*s+Q[:,2][:,None,None]*mid,0)
        F=f+t[:,None]*g-(W[:,0,None]+W[:,1,None]*s+W[:,2,None]*mid)
        hi=np.where(F>0,mid,hi);lo=np.where(F>0,lo,mid)
    y=lo.min(0); x=lo.argmin(0)
    p=ev(P,s,y).argmin(0);q=ev(Q,s,y).argmin(0)
    if ctrl: x=rng.permutation(x)
    stat=dict(R=0,Rbad=0,H=0,Hbad=0,runs=0,arcs=int((np.diff(x)!=0).sum()+1),trip=len(set(zip(p,q,x))))
    def iv(A,i):  # y interval of cell i at each s
        d=A-A[i]; c=d[:,0,None]+d[:,1,None]*s; m=d[:,2]
        up=np.full(n,1e9);dn=-up;ok=np.ones(n,bool)
        for k in range(len(A)):
            if k==i: continue
            if m[k]>1e-12: dn=np.maximum(dn,-c[k]/m[k])
            elif m[k]<-1e-12: up=np.minimum(up,-c[k]/m[k])
            else: ok&=c[k]>0
        return dn,up,ok&(up>dn+1e-9)
    for A,z in((P,p),(Q,q)):
        I={i:iv(A,i) for i in set(z)}
        for h in set(x):
            idx=np.flatnonzero(x==h)
            if len(idx)>14: idx=np.sort(rng.choice(idx,14,False))
            for a,b in itertools.combinations(idx,2):
                if b-a<2: continue
                ia,ib=I[z[a]],I[z[b]]
                if not(ia[2][b] and ib[2][a]): continue
                top=np.maximum(ia[1][a+1:b],ib[1][a+1:b])
                stat['R']+=1; stat['Rbad']+=bool((y[a+1:b]>top+1e-6).any())
        for c in np.flatnonzero(np.diff(z)):
            d=A[z[c]]-A[z[c+1]]
            if abs(d[2])<1e-9: continue
            v0=d[0]+d[1]*s[c]+d[2]*y[c];v1=d[0]+d[1]*s[c+1]+d[2]*y[c+1]
            if v0==v1: continue
            l=v0/(v0-v1);sc=s[c]+l*(s[c+1]-s[c]);yc=y[c]+l*(y[c+1]-y[c])
            vals=A[:,0]+A[:,1]*sc+A[:,2]*yc
            if vals.min()<vals[z[c]]-1e-7: continue
            below=y<-(d[0]+d[1]*s)/d[2]-1e-3
            L=set(x[:c+1][below[:c+1]]);Rr=set(x[c+1:][below[c+1:]])
            stat['H']+=len(L|Rr); stat['Hbad']+=len(L&Rr)
    cr={}
    for k,z in enumerate((p,q)):
        for c in np.flatnonzero(np.diff(z)): cr.setdefault((k,)+tuple(sorted((z[c],z[c+1]))),[]).append(c)
    for a in [k for k in cr if k[0]==0]:
        for b in [k for k in cr if k[0]==1]:
            e=sorted([(c,0) for c in cr[a]]+[(c,1) for c in cr[b]])
            stat['runs']=max(stat['runs'],1+sum(e[i][1]!=e[i+1][1] for i in range(len(e)-1)))
    return stat
S=np.linspace(-1.5,1.5,3001)+1e-5
for ctrl in(False,True):
    tot={}
    for it in range(40):
        n=int(rng.integers(5,16)); sc=rng.choice([.3,1,3])
        if it%4==0: # n^2-arc example (coords: x->y uphill)
            k=n//2; j=np.arange(-k,k+1)*.3
            T=np.stack([j**2,-2*j,0*j+1],1);P=T[::2].copy();Q=T[1::2].copy()
            u=np.linspace(-.45,.45,n)*.3;t=(1-u/2)/(1+u/2);W=np.stack([u*u/4/(1+u/2),0*u,0*u],1)
            P+=rng.normal(size=P.shape)*1e-4
        else:
            def gen(): 
                u=rng.normal(size=(n,2))*[1,.3]*1.0
                u[:,1]=np.clip(u[:,1],-.8,.8)
                return np.stack([(u**2).sum(1)+rng.normal(size=n)*.02,-2*u[:,0],-2*u[:,1]],1)
            P,Q=gen(),gen();t=np.exp(rng.normal(size=n)*sc)
            W=np.zeros((n,3));W[:,1]=rng.normal(size=n)*2
            W[:,2]=(P[:,2].min()+t*Q[:,2].min())-rng.uniform(.05,2,size=n)*(1+t)
            for i in range(n):
                s0=rng.uniform(-1.2,1.2)
                W[i,0]=(P[:,0]+P[:,1]*s0).min()+t[i]*(Q[:,0]+Q[:,1]*s0).min()-W[i,1]*s0
        r=run(P,Q,t,W,S,ctrl)
        for a,b in r.items(): tot[a]=max(tot.get(a,0),b) if a in('runs','arcs','trip') else tot.get(a,0)+b
    print('control shuffled hubs' if ctrl else 'true',tot)
