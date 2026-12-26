# (i) T6 exact: no supporting function; T7 exact: (DIR), members, strips. (ii) FLOAT: return rule "no member between two members of one hub has b higher than both"
from sympy import Matrix
m=3;M=3;Q=4*(M+m)
A={i:(0,0,1,Q**(2*i)) for i in range(0,m)};B={j:(1,-(M+j),0,Q**(2*j-1)) for j in range(1,m+1)};C={k:(1,M+k,Q**(2*k),0) for k in range(1,m+1)}
allv=list(A.values())+list(B.values())+list(C.values()); r=[]
for j in B:
  for k in C:
    if j-k in A:
      f=Matrix([A[j-k],B[j],C[k]]).nullspace()[0]; s=[(Matrix([v])*f)[0] for v in allv]
      r.append((len([1 for x in s if x>0]),len([1 for x in s if x<0]),len([1 for x in s if x==0])))
print("T6 (+,-,0) per triangle:",r)
n=6;R=range(n);a=[(1,0,i*i,-2*i,0,0) for i in R];b=[(0,1,j*j,0,-2*j,0) for j in R];x={z:(1,1,z*z,2*z,2*z,2) for z in range(-2*n+2,1)}
ok=0
for i in R:
  for j in R:
    f=(i*i,j*j,1,i,j,i*j); ev=lambda v:sum(p*q for p,q in zip(f,v))
    # sheet's order of the coefficient vector: values on a_k,b_k,x_z
    va=[ev(v) for v in a];vb=[ev(v) for v in b];vx={z:ev(x[z]) for z in x}
    ok+=va==[(k-i)**2 for k in R] and vb==[(k-j)**2 for k in R] and all(vx[z]==(z+i+j)**2 for z in x)
print("T7 members",ok,"of",n*n)
import numpy as np,time
rng=np.random.default_rng(5)
for name in ('b1=0','free','b1 rises','b1 falls'):
  tot=bad=0;t0=time.time()
  while time.time()-t0<35:
    n=5;C2=np.exp(rng.uniform(-1,1,(n,2)));c1,c2=C2.T;a2=rng.uniform(-.9,.9,n)*(c2/c1).min();b1=rng.uniform(-.9,.9,n)*(c1/c2).min()
    s=np.sort(rng.uniform(-1,1,n));P=np.c_[s*s,-2*s,rng.uniform(-1,1,n)];s=rng.permutation(s*1.1);Qm=np.c_[s*s+rng.normal(0,.1,n),-2*s,np.sort(rng.uniform(-1,1,n))]
    if name=='b1=0':b1=b1*0
    if name=='b1 rises':b1=-np.sort(-b1)   # small Y-gradient = high level = large b1
    if name=='b1 falls':b1=np.sort(b1)
    dt=1-np.outer(a2,b1);G=np.array([[((c1-b1[j]*c2)*P[i,2]+(c2-a2[i]*c1)*Qm[j,2])/dt[i,j] for j in range(n)] for i in range(n)])
    W=np.c_[rng.normal(0,.2,n),-2*rng.uniform(-2,2,n),G.min((0,1))-.05]
    H=np.linspace(-2,2,161);lo=np.full(161,-1e3);hi=-lo
    def ev(Y):
      v=np.array([H*0+1,H,Y]);p=P@v;q=Qm@v;y1=(p*0).max(0)
      for _ in range(60):
        y2=(-b1[:,None]*y1-q).max(0);y1=(-a2[:,None]*y2-p).max(0)
      F=-(np.outer(c1,y1)+np.outer(c2,y2)+W@v);return F.max(0),F.argmax(0),(-b1[:,None]*y1-q).argmax(0)
    for _ in range(45):
      mm=(lo+hi)/2;u=ev(mm)[0]>0;hi=np.where(u,mm,hi);lo=np.where(u,lo,mm)
    _,h,l=ev((lo+hi)/2);tot+=1;f=0
    for h0 in set(h):
      w=np.where(h==h0)[0]
      for u in w:
        for t in w[w>u+1]:
          if l[u+1:t].min()<min(l[u],l[t]) and all((l[:u+1]==q).any() and (l[t:]==q).any() for q in (l[u],l[t])):f=1   # index = Y-gradient rank, small = high
    bad+=f
  print(name,'systems',tot,'with a violation of the return rule',bad)
