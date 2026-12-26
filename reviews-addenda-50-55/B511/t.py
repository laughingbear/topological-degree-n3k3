import random, sys, time
from fractions import Fraction as Fr
import numpy as np
# ---------- EXACT: identity of Fact 0, Fact 1 signs
random.seed(int(sys.argv[1])); rnd=lambda lo,hi:Fr(random.randint(int(lo*1000),int(hi*1000)),1000)
def dot(u,v): return u[0]*v[0]+u[1]*v[1]
def solve(l1,r1,l2,r2):
    d=l1[0]*l2[1]-l1[1]*l2[0]; return ((r1*l2[1]-r2*l1[1])/d,(l1[0]*r2-l2[0]*r1)/d)
ex=0;mu0=0;same=0
for T in range(1500):
    n=random.randint(2,6)
    X=[(rnd(.1,5),rnd(.1,5),rnd(-3,3)) for _ in range(n)]
    m21=min(x[1]/x[0] for x in X); m12=min(x[0]/x[1] for x in X)   # sheet's (separate) bounds, margin .95
    A=[(Fr(1),rnd(-.95,.95)*m21,rnd(-3,3)) for _ in range(n)]
    B=[(rnd(-.95,.95)*m12,Fr(1),rnd(-3,3)) for _ in range(n)]
    beta=max(b[0] for b in B)
    c=[(i,j) for i in range(n) for j in range(n) for y in [solve(A[i],-A[i][2],B[j],-B[j][2])]
       if all(dot(a,y)+a[2]>=0 for a in A) and all(dot(b,y)+b[2]>=0 for b in B)]
    assert c; ys={solve(A[i],-A[i][2],B[j],-B[j][2]) for i,j in c}; assert len(ys)==1; y=ys.pop()
    i1,j1=c[0]; a1,b1=A[i1],B[j1]; S=beta*y[0]+y[1]
    # y* minimal among all feasible vertices
    allv=A+B
    for u in range(len(allv)):
        for v in range(u):
            if allv[u][0]*allv[v][1]!=allv[u][1]*allv[v][0]:
                z=solve(allv[u],-allv[u][2],allv[v],-allv[v][2])
                if all(dot(g,z)+g[2]>=0 for g in allv): assert beta*z[0]+z[1]>=S
    def L(a,b,x): z=solve(a,-a[2],b,-b[2]); return -(dot(x,z)+x[2])
    for a in A:
        for x in X:
            z=solve(a,-a[2],x,-x[2]); D=beta*z[0]+z[1]-S
            sg=(1-a[1]*beta)/(x[1]-a[1]*x[0]); rho=(x[0]-beta*x[1])/(x[1]-a[1]*x[0])
            A0=(x[0]-b1[0]*x[1])/(1-a[1]*b1[0]); th=rho/A0
            assert th>0 and sg-th>=0 and D==th*L(a,b1,x)+(sg-th)*L(a1,b1,x)
            ex+=1; mu0+=(sg==th); same+=(a is a1)
            if a is a1 and dot(x,y)+x[2]>=0: assert D<=0
            if dot(x,y)+x[2]<=0: assert D>=0
print("EXACT Fact0/1 cases",ex,"mu=0:",mu0,"a=a':",same)
# ---------- FLOAT: whole systems with tight (DIR)
rng=np.random.default_rng(int(sys.argv[1])); t0=time.time()
st=dict(sys=0,members=0,f1=0,pairs=0,maxcross=0,cross2=0,V=0,Vbad=0,Vno=0,Vnobad=0,R=0,Rbad=0,Rno=0,Rnobad=0)
while time.time()-t0<float(sys.argv[2]):
    n=int(rng.integers(3,8)); sc=rng.choice([.3,1.,3.])
    C=np.exp(rng.uniform(-1.5,1.5,(n,2))); m21=(C[:,1]/C[:,0]).min(); m12=(C[:,0]/C[:,1]).min()
    a2=rng.uniform(-.95,.95,n)*m21; b1=rng.uniform(-.95,.95,n)*m12
    # curved position: tangent-like p,q,w + noise ; coords const,X,Y
    def fam(k):
        s=np.sort(rng.uniform(-1,1,n)); M=np.zeros((n,3)); M[:,0]=k*s*s+rng.normal(0,.05,n); M[:,1]=-2*k*s+rng.normal(0,.05,n); M[:,2]=rng.uniform(-sc,sc,n); return M
    P=fam(rng.uniform(.2,2)); Q=fam(rng.uniform(.2,2))
    W=np.zeros((n,3)); W[:,0]=rng.normal(0,.15,n); W[:,1]=rng.normal(0,.6,n)
    dt=1-np.outer(a2,b1)
    Ac=(C[:,0][None,None,:]-b1[None,:,None]*C[:,1][None,None,:])/dt[:,:,None]
    Bc=(C[:,1][None,None,:]-a2[:,None,None]*C[:,0][None,None,:])/dt[:,:,None]
    G=Ac*P[:,2][:,None,None]+Bc*Q[:,2][None,:,None]
    W[:,2]=G.min((0,1))-rng.choice([.02,.2],n)
    beta=b1.max(); H=np.linspace(-1.5,1.5,301)
    def corner(X,Y,mask=None):  # arrays -> labels, y* ; brute via contraction-free enumeration
        v=np.stack([np.ones_like(X),X,Y]); p=P@v; q=Q@v  # n x N
        d=dt[:,:,None]; y1=(-p[:,None]+a2[:,None,None]*q[None])/d; y2=(-q[None]+b1[None,:,None]*p[:,None])/d
        va=(y1[None]+a2[:,None,None,None]*y2[None]+p[:,None,None]).min(0)
        vb=y1[None]+0; vb=(b1[:,None,None,None]*y1[None]+y2[None]+q[:,None,None])
        if mask is not None:
            vb=np.where(mask[:,None,None,None],vb,np.inf)
        vb=vb.min(0); f=np.minimum(va,vb)
        if mask is not None: f=np.where(mask[None,:,None],f,-np.inf)
        k=f.reshape(n*n,-1).argmax(0); i,j=k//n,k%n; r=np.arange(len(X)); return i,j,y1[i,j,r],y2[i,j,r],f[i,j,r]
    def bis(fn,N,lo=-1e4,hi=1e4):
        lo=np.full(N,lo);hi=np.full(N,hi)
        for _ in range(60):
            m=(lo+hi)/2; pos=fn(m)>0; hi=np.where(pos,m,hi); lo=np.where(pos,lo,m)
        return (lo+hi)/2
    def Fall(X,Y):
        i,j,y1,y2,_=corner(X,Y); return -(C[:,0][:,None]*y1+C[:,1][:,None]*y2+W@np.stack([np.ones_like(X),X,Y]))
    Yg=bis(lambda Y:Fall(H,Y).max(0),len(H)); i,j,y1,y2,_=corner(H,Yg); hx=Fall(H,Yg).argmax(0)
    st['sys']+=1; st['members']+=len(set(zip(i,j,hx)))
    BC=np.zeros((n,n,len(H)))
    for a in range(n):
        for x in range(n):
            def Dax(Y):
                v=np.stack([np.ones_like(H),H,Y]); p=P[a]@v; w=W[x]@v; d=C[x,1]-a2[a]*C[x,0]
                s=((beta*(-p*C[x,1]+a2[a]*w))+(-w+C[x,0]*p))/d
                _,_,u1,u2,_=corner(H,Y); return s-beta*u1-u2
            BC[a,x]=bis(Dax,len(H))
    tol=1e-6
    for k in range(len(H)):
        st['f1']+=int((Yg[k]>BC[i[k],:,k]+tol).any() or (Yg[k]<BC[:,hx[k],k]-tol).any())
    F=BC.reshape(n*n,-1)
    for u in range(n*n):
        for v in range(u):
            d=F[u]-F[v]; d=d[abs(d)>tol]; c=int((np.sign(d[1:])!=np.sign(d[:-1])).sum()) if len(d) else 0
            st['pairs']+=1; st['maxcross']=max(st['maxcross'],c); st['cross2']+=(c==2)
    # Lemmas V, R : C_M as vertical ranges at each height
    YY=np.linspace(-6,6,241); XX=np.repeat(H[::6],len(YY)); Yv=np.tile(YY,len(H[::6])); hh=H[::6]; g=slice(None,None,6)
    Yk,ik,jk,xk=Yg[g],i[g],j[g],hx[g]
    for M in range(n):
        _,jj,_,_,_=corner(XX,Yv,b1<=b1[M]); inC=(jj==M).reshape(len(hh),-1)
        lo=np.where(inC.any(1),YY[inC.argmax(1)],np.nan); up=np.where(inC.any(1),YY[len(YY)-1-inC[:,::-1].argmax(1)],np.nan)
        for s in range(len(hh)):
            for t in range(s+2,len(hh)):
                mid=np.arange(s+1,t); lam=(hh[mid]-hh[s])/(hh[t]-hh[s])
                if ik[s]==ik[t] and lo[s]<Yk[s]-1e-6 and lo[t]<Yk[t]-1e-6:   # highest point of C_M strictly below z
                    cs=min(up[s],YY[YY<Yk[s]-1e-6].max()); ct=min(up[t],YY[YY<Yk[t]-1e-6].max())
                    seg=cs+lam*(ct-cs); bad=(Yk[mid]<=seg-1e-6).any(); ok=b1[jk[s]]<=b1[M] and b1[jk[t]]<=b1[M]
                    st['V' if ok else 'Vno']+=1; st['Vbad' if ok else 'Vnobad']+=int(bad)
                if xk[s]==xk[t] and jk[t]==M and (jk[:s]==M).any() and Yk[s]<lo[s]-.05-1e-6:
                    bad=(Yk[mid]>up[mid]+.05+1e-6).any(); ok=b1[jk[s]]<=b1[M]
                    st['R' if ok else 'Rno']+=1; st['Rbad' if ok else 'Rnobad']+=int(bad)
print("FLOAT",st)
