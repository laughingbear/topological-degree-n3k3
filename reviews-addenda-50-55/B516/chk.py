# FLOAT: deterministic steps of Lemma L, Cor, D on random/curved/clustered/stretched sets; EXACT: T7 share
import math,random
random.seed(5)
def ang(u,w,v):
    a=(u[0]-w[0],u[1]-w[1]);b=(v[0]-w[0],v[1]-w[1])
    return abs(math.atan2(a[0]*b[1]-a[1]*b[0],a[0]*b[0]+a[1]*b[1]))
def corner(P,i,d,ML):
    th=sorted(math.atan2(p[1]-P[i][1],p[0]-P[i][0]) for j,p in enumerate(P) if j!=i)
    n=len(th);t2=th+[t+2*math.pi for t in th];best=0;j=0
    for s in range(n):
        j=max(j,s)
        while j<s+n and t2[j]<=t2[s]+3*d: j+=1
        best=max(best,j-s)
    return n-best<=ML
kinds={'rand':lambda:(random.random(),random.random()),
 'curve':lambda:(lambda t:(t,t*t))(random.random()),
 'flat':lambda:(random.random(),1e-4*random.random()),
 'clust':lambda:(random.randrange(4)+1e-3*random.random(),random.randrange(3)+1e-3*random.random())}
badL=badD=badC=0;tL=tD=0;mxc=0
for name,g in kinds.items():
  for _ in range(60):
    d=random.uniform(.05,.39);k=math.ceil(4*math.pi/d);P=[g() for _ in range(60)]
    off=random.random()
    ML=random.randrange(0,6);cs=[corner(P,i,d,ML) for i in range(60)]
    mxc=max(mxc,sum(cs)); badC+=sum(cs)>(2*ML+1)*math.ceil(2*math.pi/d)
    rho=max(math.dist(p,q) for p in P for q in P)
    for _ in range(20):
      i=random.randrange(60);u=P[i];v=random.choice(P) if random.random()<.5 else g()
      if u==v: continue
      tot=0;M=0
      for j in range(k):
        t=(j+off)*math.pi/k;f=lambda p:p[0]*math.cos(t)+p[1]*math.sin(t)
        lo,hi=sorted((f(u),f(v)));c=sum(lo<f(p)<hi for p in P);M=max(M,c)
      L=sum(p!=u and p!=v and ang(u,p,v)>d for p in P);tL+=1
      badL+= L>2*math.pi*M/d
      r=8*rho/d*random.uniform(1.0001,3);a=random.uniform(0,6.2832);s=random.uniform(.5,2)
      # homothety with ratio s and centre u; image of group, hub far away
      W=[(u[0]+s*(p[0]-u[0]),u[1]+s*(p[1]-u[1])) for p in P];v=(u[0]+r*math.cos(a),u[1]+r*math.sin(a))
      L=sum(j!=i and ang(u,w,v)>d for j,w in enumerate(W));tD+=1
      badD+= (not cs[i]) and L<=ML
print('L tests',tL,'bad',badL,'| D tests',tD,'bad',badD,'| Cor bad',badC,'max corners',mxc)
for n in (8,16,32,64):
  # direction v1: a_i:-2i, b_j:0, hub -2(i+j); hubs strictly between: j-1 (labels 2..2n)
  tr=sum(sum(-2*(i+j)<-2*z<-2*i for z in range(2,2*n+1))>4 for i in range(1,n+1) for j in range(1,n+1))
  print(n,tr/n/n)
