import numpy as np, time, itertools
from fractions import Fraction as Fr
# exact: hypotheses hold in T6 (hubs=A ratio 0, straight group=B, free end group=C) and T7
for m in (2,4,6):
  for M in (m,3*m):
    Q=4*(M+m); ok=True
    for j in range(1,m+1):
      for k in range(1,m+1):
        for i in range(-m,m+1):
          T=Fr(M+k,Q**(2*k)); gx=Fr(1,Q**(2*k))+T*Fr(1,M+j)
          ok&= T>0 and gx>0
    print("T6 m,M",m,M,"T>0 and DIR' with e=x1:",ok)
rng=np.random.default_rng(501); t0=time.time()
def runs(P,A2,Qm,W,R):
  # functions (s-coef, height coef, const); e = s direction
  T=1-A2
  nP,nQ,nX=len(P),len(Qm),len(W)
  L=(P[:,None,None]+T[:,None,None,None]*Qm[None,:,None]-W[None,None]) # p,q,x,3
  S=L[...,0]; 
  root=-(L[...,1][...,None]*R+L[...,2][...,None])/S[...,None]
  hx=root.max(axis=(0,1)); x=hx.argmin(0); s=hx.min(0)
  qv=Qm[:,0][:,None]*s+Qm[:,1][:,None]*R+Qm[:,2][:,None]; g=qv.min(0)
  pa=(P[:,0][:,None]*s+P[:,1][:,None]*R+P[:,2][:,None]-A2[:,None]*g).argmin(0)
  N=1+(x[1:]!=x[:-1]).sum()
  best=bdn=0
  for i,j in itertools.combinations(range(nQ),2):
    d=Qm[i]-Qm[j]
    if abs(d[0])<1e-9: continue
    G=-(d[1]*R+d[2])/d[0]; u=s-G
    c=np.nonzero(u[1:]*u[:-1]<0)[0]
    c=[k for k in c if abs(g[k]-qv[i,k])<2*abs(qv[i,k]-qv[j,k])+1e-7 and abs(g[k+1]-qv[i,k+1])<2*abs(qv[i,k+1]-qv[j,k+1])+1e-7 and min(qv[i,k],qv[j,k])<=g[k]+1e-9]
    if len(c)<2: continue
    isc=np.zeros(len(R),bool); isc[c]=True
    for p in range(nP):
      for up in (1,0):
        b=(pa==p)&((u>0) if up else (u<0)); last=None;n=0
        # A-type run count, start with A
        idx=np.nonzero(b|isc)[0]; w=0
        for k in idx:
          if b[k] and last=='A': last='B';n+=1
          if isc[k] and last!='A': last='A';n+=1
          if b[k+1 if k+1<len(R) else k] and isc[k] and last=='A': pass
        if last=='B': n-=1
        if up: best=max(best,n)
        else: bdn=max(bdn,n)
  return N,best,bdn
R=np.linspace(-3,3,3001); res={}; mx=0;cnt=0;hist={}
while time.time()-t0<40:
  n=int(rng.integers(3,14)); k=rng.uniform(.3,3)
  def grp(c,sg):
    z=rng.uniform(-3,3,n); return np.c_[rng.normal(0,.25,n)+c, sg*2*z*k+rng.normal(0,.2,n), -sg*z*z*k+rng.normal(0,.2,n)]
  P=grp(1.2,rng.choice([-1,1,.3])*-1.);Qm=grp(1.2,rng.choice([-1,1,.3])*-1.);W=grp(-1.2,rng.choice([1,-1,.3])*1.)
  A2=rng.uniform(-.9,.9,n)
  if ((P[:,0].min()+min((1-A2.max())*Qm[:,0].min(),(1-A2.min())*Qm[:,0].min())-W[:,0].max())<=.02): continue
  N,b,d=runs(P,A2,Qm,W,R); cnt+=1; hist[(b,d)]=hist.get((b,d),0)+1; mx=max(mx,N/(2*n-1))
print("cases",cnt,"max N/(2X-1)",round(mx,2),"max runs starting+ending on wall: above",max(k[0] for k in hist),"below",max(k[1] for k in hist)); print(sorted(hist.items()))
