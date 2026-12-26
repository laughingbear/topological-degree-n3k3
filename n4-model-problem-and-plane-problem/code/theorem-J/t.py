import numpy as np, itertools, time
rng=np.random.default_rng(5); t0=time.time()
bad1=badc=ev=evbad=0; maxc=0; tl=0; cases=0; mul=0
Xs=np.linspace(-3,3,1501)
while time.time()-t0<45:
    n=rng.integers(3,8); cases+=1
    def aff(k,conv,sl): # near tangents of a parabola, X-slope, const, Y-slope
        u=rng.uniform(-2.5,2.5,k); d=rng.choice([0,.05,.3])
        return np.stack([-2*u*conv+d*rng.normal(size=k), u*u*conv+d*rng.normal(size=k), rng.uniform(*sl,k)],1)
    P=aff(n,rng.choice([0,.1,1]),(.5,3)); Q=aff(n,rng.choice([.1,1]),(.2,2)); W=aff(n,rng.choice([-1,-.1,0,.1,1]),(-2,.4))
    if rng.random()<.5: Q[:,2]=np.sort(Q[:,2])[::-1][np.argsort(np.argsort(-Q[:,0]))]
    a2=rng.uniform(-1,.5,n); t=rng.uniform(.6,2.5,n)
    lin=lambda M,X:M[:,0]*X+M[:,1]
    # Y of B_ax: E=min_b p+s q-w ; zero: Y = max_b of -(lin)/(slope)
    s=t[None]-a2[:,None]
    B=np.empty((len(Xs),n,n)); lab=[];Y=np.empty(len(Xs))
    for i,X in enumerate(Xs):
        pl,ql,wl=lin(P,X),lin(Q,X),lin(W,X)
        num=pl[:,None,None]+s[:,:,None]*ql-wl[None,:,None]; den=P[:,2][:,None,None]+s[:,:,None]*Q[:,2]-W[:,2][None,:,None]
        assert (den>0).all()
        R=-num/den; B[i]=R.max(2)        # b with E smallest = largest root
        col=B[i].max(0)                  # F_x zero = max over a
        x=col.argmin(); a=B[i][:,x].argmax(); b=R[a,x].argmax(); Y[i]=col[x]; lab.append((a,b,x))
    lab=np.array(lab)
    for i in range(0,len(Xs),7):
        a,b,x=lab[i]
        if (B[i][a]<Y[i]-1e-9).any() or (B[i][:,x]>Y[i]+1e-9).any(): bad1+=1
    F=B.reshape(len(Xs),-1)
    for u,v in itertools.combinations(range(n*n),2):
        d=np.sign(F[:,u]-F[:,v]); d=d[np.abs(F[:,u]-F[:,v])>1e-10]
        c=(d[1:]!=d[:-1]).sum(); maxc=max(maxc,c); badc+=c>2
print("cases",cases,"Fact1 violations",bad1,"curve pairs crossing >2:",badc,"max crossings",maxc)
# Lemma 3 count: abstract test, adversarial random sign tables: below[i,k,l]; only forced: z_i below, z_k above
def events(ab): # ab[i,k,l]=1 if z_l above B_ik
    m=len(ab); e1=e2=e3=0
    I=np.arange(m)
    for k in range(m):
        M=ab[:,k,:].copy(); M[I,I]=0; M[k]=0; M[:,k]=0; e1+=(M*M.T).sum()
    be=1-ab
    for i in range(m):
        M=be[i].copy(); M[I,I]=0; M[i]=0; M[:,i]=0; e2+=(M*M.T).sum()
    u=ab.sum(2); e3=(u*(m-u)).sum()
    return e1/m**3,e2/m**3,e3/m**4
m=60; worst=9
for tr in range(200):
    kind=tr%4; r=rng.random((m,m))
    if kind==0: th=np.where(r<rng.random(),0.,1.)
    elif kind==1: th=(np.add.outer(np.arange(m),-np.arange(m))>rng.integers(-m,m))*1.
    elif kind==2: th=np.repeat((rng.random(m)<.5)[:,None]*1.,m,1)
    else: th=(rng.random((m,m))<rng.random((m,1)))*1.
    ab=(rng.random((m,m,m))<th[:,:,None]).astype(int)
    for i in range(m):
        ab[i,:,i]=0; ab[:,i,i]=1
    e=events(ab); worst=min(worst,max(e[0],e[1],e[2]*3.4))
print("Lemma 3: smallest max(event1/m^3, event2/m^3, 3.4*event3/m^4) =",worst)
