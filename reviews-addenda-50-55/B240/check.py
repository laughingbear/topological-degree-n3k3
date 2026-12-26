# float check of steps 2,4,5,6,7 (right type, chart x3=1). own code of B240
import numpy as np, sys
from scipy.spatial import ConvexHull
def run(seed,a,ap,N,eps,shape):
    g=np.random.default_rng(seed)
    if shape=='ball':
        P=g.normal(size=(a,3));P/=np.linalg.norm(P,axis=1)[:,None]
    else: # paraboloid cap, all cells in the chart
        u=g.uniform(-1,1,(a,2));P=np.c_[u,-(u**2).sum(1)/2]
    t=np.sort(g.uniform(-1,1,ap));Q=np.c_[0*t,t,-t*t/2]
    P=P[np.argsort(P[:,0])];al=P[:,0]
    # hubs just above K at random chart points
    Y=np.c_[g.uniform(-1.5,1.5,(N,2)),np.ones(N)]
    V=P[(Y@P.T).argmax(1)]+Q[(Y@Q.T).argmax(1)]
    B=V+g.exponential(eps,(N,1))*Y/ (Y**2).sum(1)[:,None]
    m=(al[None,:]<B[:,:1]).sum(1)
    hull=ConvexHull(P);E=set()
    for s in hull.simplices:
        for i in range(3):E.add(tuple(sorted((s[i],s[(i+1)%3]))))
    deg=np.zeros(a+1,int)
    for i,j in E:deg[i]+=1;deg[j]+=1
    # rows: change points of upper envelope of Q (parabola: all present)
    w=(t[1:]+t[:-1])/2
    bad2a=bad2b=lines=0;piece={};S=24;tot=0.
    for j in range(ap-2):
        hs=w[j]+(w[j+1]-w[j])*(np.arange(S)+.5)/S
        rec=[]
        for h in hs:
            hQ=(Q[:,1]*h+Q[:,2]).max()
            cP=P[:,1]*h+P[:,2]
            cB=B[:,1]*h+B[:,2]
            # b>=p+hQ for all p: (al-b1)x <= cB-cP-hQ
            A=al[None,:]-B[:,:1];C=cB[:,None]-cP[None,:]-hQ
            with np.errstate(all='ignore'):
                r=C/A
            up=np.where(A>0,r,np.inf);lo=np.where(A<0,r,-np.inf)
            x=up.min(1);c=up.argmin(1);ok=(lo.max(1)<=x)&np.isfinite(x)
            d={}
            for b in np.nonzero(ok)[0]:
                v=B[:,0]*x[b]+cB
                if v.argmax()==b:d[b]=c[b]+1  # 1-based index
            rs=[d[b]-m[b] for b in d];ms=[m[b] for b in d]
            lines+=1
            if sum(rs)>a or min(rs,default=1)<1:bad2a+=1
            if len(set(ms))<len(ms):bad2b+=1
            rec.append(d)
        for b in set.intersection(*[set(d) for d in rec]) if rec else ():
            cs=[d[b] for d in rec];piece[b,j]=cs
    # greedy family: distinct (b,p),(p,j), (b,j)
    fam={};ub=set();uj=set()
    for (b,j) in sorted(piece,key=lambda k:len(set(piece[k]))):
        for c in sorted(set(piece[b,j]),key=lambda c:-c):
            if (b,c) not in ub and (c,j) not in uj:
                fam[b,j]=c;ub.add((b,c));uj.add((c,j));break
    f=len(fam)
    if not f:return (0,)
    av={k:np.mean(piece[k])-m[k[0]] for k in fam}
    s4=sum(av.values())<=a*ap+1e-9
    R=int(2*a*ap/f)
    kept=[k for k in fam if min(piece[k])-m[k[0]]<=R]
    cnt={}
    for b,j in kept:cnt[b]=cnt.get(b,0)+1
    dd=lambda mm:deg[mm:mm+R].sum()
    s5=all(cnt[b]<=R+2*dd(m[b]) for b in cnt)
    # step 5 in the sharp form: members outside I_b <= 2*walls leaving I_b
    s5b=True
    for b in cnt:
        I=set(range(m[b],m[b]+R));W=sum((i in I)!=(j in I) for i,j in E)
        s5b&=sum(1 for k in kept if k[0]==b and fam[k]-1 not in I)<=2*W
    cm={}
    for b in cnt:cm[m[b]]=cm.get(m[b],0)+cnt[b]
    s6=all(v<=ap for v in cm.values())
    H=np.bincount(m,minlength=a+1)
    tot=sum(min(ap,H[q]*(R+2*dd(q))) for q in range(a))
    s7=f/2<=len(kept)<=tot<=np.sqrt(13*a*ap*N*R)+1e-9
    sd=sum(dd(q) for q in range(a))<=6*a*R
    return f,R,len(kept),lines,bad2a,bad2b,s4,s5,s5b,s6,s7,sd,round(f/((a*ap)**(2/3)*N**(1/3)),3)
bad=0;n=0;best=0;L=0;F=0
for shape in('ball','cap'):
  for a,ap,N in((8,8,8),(12,20,12),(20,20,20),(40,40,40),(20,40,80)):
    for eps in(.003,.03,.3):
      for s in range(6):
        r=run(s,a,ap,N,eps,shape);n+=1
        if r[0]==0:continue
        L+=r[3];F+=r[0];best=max(best,r[-1])
        if r[4] or r[5] or not all(r[6:12]):bad+=1;print(shape,a,ap,N,eps,s,r)
print('instances',n,'lines',L,'family members in all',F,'violations',bad,'largest f/((aa\')^(2/3)N^(1/3))',best)
