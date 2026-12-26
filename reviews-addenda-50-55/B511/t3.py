import sys,numpy as np,time
rng=np.random.default_rng(77)
for name in (sys.argv[1],):
  tot=bad=0;t0=time.time()
  while time.time()-t0<150:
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
    if f and bad<=2: print(name,'hubs',''.join(map(str,h)),'\n b',''.join(map(str,l)),'\n',[z.tolist() for z in (c1,c2,a2,b1,P,Qm,W)],flush=True)
  print(name,'systems',tot,'with a violation of the return rule',bad)
