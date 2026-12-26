import numpy as np, sys, time
from fractions import Fraction as Fr
import random
# ---- exact test of Fact 0 identity, S at the corner, Fact 1
random.seed(5); ex=0; exbad=0; mu0=0; same=0
def r(lo,hi): return Fr(random.randint(int(lo*60),int(hi*60)),60)
def exact():
    global ex,exbad,mu0,same
    n=random.randint(2,5)
    A=[(r(-.4,.4),r(-3,3)) for _ in range(n)]; B=[(r(-.4,.4),r(-3,3)) for _ in range(n)]
    X=[(r(1,2),r(1,2),r(-3,3)) for _ in range(n)]
    be=max(b[0] for b in B)
    if random.random()<.3: be=(be+Fr(2,5))/2
    def pt(a,b):
        d=1-a[0]*b[0]; return ((-a[1]+a[0]*b[1])/d,(-b[1]+b[0]*a[1])/d)
    cor=[(i,j) for i in range(n) for j in range(n) for y in [pt(A[i],B[j])]
         if all(y[0]+a[0]*y[1]+a[1]>=0 for a in A) and all(b[0]*y[0]+y[1]+b[1]>=0 for b in B)]
    ys={pt(A[i],B[j]) for i,j in cor}
    if len(ys)!=1: exbad+=1; print('corner',ys); return
    y=ys.pop(); S=be*y[0]+y[1]
    def L(a,b,x):
        z=pt(a,b); return -(x[0]*z[0]+x[1]*z[1]+x[2])
    for (i,j) in cor:
      ap,bp=A[i],B[j]; mu=(be-bp[0])/(1-ap[0]*bp[0])
      mu0+=mu==0
      for a in A:
        for x in X:
          c1,c2,w=x; d=c2-a[0]*c1
          Y=((-a[1]*c2+a[0]*w)/d,(-w+c1*a[1])/d)
          assert Y[0]+a[0]*Y[1]+a[1]==0 and c1*Y[0]+c2*Y[1]+w==0
          D=be*Y[0]+Y[1]-S
          sg=(1-a[0]*be)/d; rho=(c1-be*c2)/d; AA=(c1-bp[0]*c2)/(1-a[0]*bp[0]); th=rho/AA
          ex+=1; same+=(a==ap)
          if not(D==th*L(a,bp,x)+(sg-th)*L(ap,bp,x) and th>0 and sg-th>=0): exbad+=1
          # Fact 1 pointwise: a active and x(y*)>=0 => D<=0 ; x(y*)=0 after shift => D>=0
          xv=c1*y[0]+c2*y[1]+w
          if y[0]+a[0]*y[1]+a[1]==0 and ((xv>=0)!=(D<=0)): exbad+=1
          w2=w-xv; Y2=((-a[1]*c2+a[0]*w2)/d,(-w2+c1*a[1])/d)
          if be*Y2[0]+Y2[1]-S<0: exbad+=1
for _ in range(3000): exact()
print('EXACT identity/Fact1 cases',ex,'mu=0:',mu0,"a=a':",same,'bad',exbad)
# ---- floating: whole plane, Facts 1,2, Lemmas V,R
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def case(mode,ctrl=False):
    n=rng.integers(4,9); E=.45
    a2=rng.uniform(-E,E,n); b1=rng.uniform(-E,E,n)
    c1=rng.uniform(1,2,n); c2=rng.uniform(1,2,n)
    if mode==0:
        P=np.c_[rng.normal(size=n)*2,rng.uniform(.3,3,n),rng.normal(size=n)]
        Q=np.c_[rng.normal(size=n)*2,rng.uniform(.3,3,n),rng.normal(size=n)]
        W=np.c_[rng.normal(size=n)*2,rng.uniform(-3,.3,n),rng.normal(size=n)]
    else: # near-tangent envelopes: many labels active
        j=np.sort(rng.uniform(-2,2,(3,n)),axis=1)
        z=lambda s:rng.normal(size=n)*.05
        P=np.c_[-2*j[0]+z(0),1+rng.uniform(0,.5,n),j[0]**2+z(0)]
        Q=np.c_[-2*j[1]+z(0),1+rng.uniform(0,.5,n),j[1]**2+z(0)]
        W=np.c_[2*j[2]+z(0),-1-rng.uniform(0,.5,n),-j[2]**2+z(0)]
        W*=rng.uniform(.5,1.5)
    be=b1.max()
    if ctrl: be=b1.min()
    Ai=(c1[None,None]-b1[None,:,None]*c2)/(1-a2[:,None,None]*b1[None,:,None])
    Bi=(c2[None,None]-a2[:,None,None]*c1)/(1-a2[:,None,None]*b1[None,:,None])
    LL=Ai[...,None]*P[:,None,None]+Bi[...,None]*Q[None,:,None]-W[None,None]   # a,b,x,3
    if LL[...,1].min()<=0: return None
    mu=(be-b1[None])/(1-a2[:,None]*b1[None]); nu=(1-a2[:,None]*be)/(1-a2[:,None]*b1[None])
    SS=-(mu[...,None]*P[:,None]+nu[...,None]*Q[None])  # a,b,3
    d=c2[None]-a2[:,None]*c1[None]
    sg=(1-a2[:,None]*be)/d; rho=(c1[None]-be*c2[None])/d
    sax=rho[...,None]*P[:,None]-sg[...,None]*W[None]   # a,x,3
    G=1501; Xs=np.tan(np.linspace(-1.5,1.5,G))
    # heights of Gamma: per x, F_x=min_ab L; zero = max over ab of zero of L (increasing)
    zL=-(LL[...,0,None]*Xs+LL[...,2,None])/LL[...,1,None]   # a,b,x,G
    zx=zL.reshape(n*n,n,G).max(0); hub=zx.argmin(0); Yg=zx.min(0)
    lab=zL.reshape(n*n,n,G).argmax(0)[hub,np.arange(G)]; la,lb=lab//n,lab%n
    if ctrl:   # S must be taken at the true corner: active pair by hand
        pass
    # B_ax: D=s-S= min over ab (sax - SS); zero in Y = max over ab of zeros
    DD=sax[:,:,None,None]-SS[None,None]          # a,x,a',b',3
    sl=DD[...,1]
    sc=np.abs(Yg)+1+np.abs(Xs)
    # D on Gamma
    V=np.stack([Xs,Yg,np.ones(G)])
    Dg=np.tensordot(sax,V,1)-np.tensordot(SS,V,1).reshape(n*n,G).max(0)
    bad1=0
    g=np.arange(G)
    bad1+=(Dg[la,:,g]/sc[:,None]>1e-9).sum()+(Dg[:,hub,g]/sc<-1e-9).sum()
    # solve zero of D by bisection
    lo=-1e6*np.ones((n*n,G)); hi=-lo
    s2=sax.reshape(n*n,3); S2=SS.reshape(n*n,3)
    for _ in range(70):
        m=(lo+hi)/2
        v=s2[:,0,None]*Xs+s2[:,1,None]*m+s2[:,2,None]-(S2[:,0,None,None]*Xs+S2[:,1,None,None]*m+S2[:,2,None,None]).max(0)
        lo=np.where(v<0,m,lo); hi=np.where(v<0,hi,m)
    Bc=(lo+hi)/2; mx=0
    for i in range(n*n):
        df=Bc[i]-Bc[i+1:]; 
        for q in df:
            k=np.abs(q)>1e-7*sc; t=np.sign(q[k]); 
            if len(t): mx=max(mx,(t[1:]!=t[:-1]).sum())
    # Lemma V, R
    bv=br=nv=nr=0
    for M in range(n):
        K=np.where(b1<=b1[M])[0]; bM=b1[M]
        mm=(bM-b1[None,K])/(1-a2[:,None]*b1[None,K]); nn=(1-a2[:,None]*bM)/(1-a2[:,None]*b1[None,K])
        T=-(mm[...,None]*P[:,None]+nn[...,None]*Q[None,K]); T=T.reshape(-1,3)+Q[M]
        # S+q_M = max T >=0 ; =0 set in Y at each X: all T<=0
        idx=rng.choice(G,60,replace=False); idx.sort()
        up=np.full(G,np.inf); dn=np.full(G,-np.inf); ok=np.ones(G,bool)
        for t in T:
            if np.abs(t).max()<1e-12: continue
            f0=t[0]*Xs+t[2]
            if t[1]>1e-12: up=np.minimum(up,-f0/t[1])
            elif t[1]<-1e-12: dn=np.maximum(dn,-f0/t[1])
            else: ok&=f0<=0
        ok&=dn<=up
        for x1 in idx:
            for x2 in idx:
                if x2<=x1+1: continue
                I=np.arange(x1+1,x2)
                if la[x1]==la[x2] and b1[lb[x1]]<=bM and b1[lb[x2]]<=bM and ok[x1] and ok[x2]:
                    h1=min(up[x1],Yg[x1]-1e-3); h2=min(up[x2],Yg[x2]-1e-3)
                    if h1>=dn[x1] and h2>=dn[x2]:
                        nv+=1; seg=h1+(h2-h1)*(Xs[I]-Xs[x1])/(Xs[x2]-Xs[x1])
                        bv+=(Yg[I]<seg-1e-9*sc[I]).any()
                if hub[x1]==hub[x2] and lb[x2]==M and (lb[:x1]==M).any() and ok[x1] and Yg[x1]<dn[x1]-1e-9:
                    nr+=1; J=I[ok[I]]; br+=(Yg[J]>up[J]+1e-9*sc[J]).any()
    return bad1,mx,bv,nv,br,nr,(la!=la[0]).any()+0,len(set(zip(la,lb,hub)))
for mode in (0,1):
    t0=time.time(); R=[]; 
    while time.time()-t0<60:
        r_=case(mode)
        if r_: R.append(r_)
    R=np.array(R); print('mode',mode,'cases',len(R),'Fact1 bad',R[:,0].sum(),'max crossings',R[:,1].max(),'hist',np.bincount(R[:,1]),'V bad/tests',R[:,2].sum(),R[:,3].sum(),'R bad/tests',R[:,4].sum(),R[:,5].sum(),'members seen avg/max',R[:,7].mean(),R[:,7].max(),flush=True)
