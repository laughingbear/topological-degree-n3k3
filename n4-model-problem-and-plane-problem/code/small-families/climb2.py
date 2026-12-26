# climb with changing pattern (uses lm.py): failing members are replaced by other allowed triples. usage np nq nx seconds seed own(0/1)
import numpy as np,time,sys,collections
from lm import *; from exact import *; from fast import save,randpat
N=tuple(int(a) for a in sys.argv[1:4]);T=float(sys.argv[4]);sd=int(sys.argv[5]);rng=np.random.default_rng(sd);seed(sd)
own=len(sys.argv)>6 and sys.argv[6]=='1'
cap=min(N[0]*N[1],N[0]*N[2],N[1]*N[2]);cand=[(i,j,x) for i in range(N[0]) for j in range(N[1]) for x in range(N[2])]
o=3*(N[0]+N[1]);ov=o+2*N[2];t0=time.time();top=0;H=collections.Counter()
def fill(keep):
    keep=list(keep);u1={(a,b) for a,b,c in keep};u2={(a,c) for a,b,c in keep};u3={(b,c) for a,b,c in keep}
    for t in rng.permutation(len(cand)):
        a,b,c=cand[t]
        if (a,b) in u1 or (a,c) in u2 or (b,c) in u3: continue
        keep.append((a,b,c));u1.add((a,b));u2.add((a,c));u3.add((b,c))
    return keep
while time.time()-t0<T:
    pat=fill([]);d=.03
    z,w,c,k=hop(*N,np.array(pat,np.int64),rstart(*N,len(pat)),d,.003,25,40)
    stall=0;good=w<d*d*.1
    while stall<250 and time.time()-t0<T and k<cap:
        r=rng.random();M=len(pat);keep=[m for m in range(M) if good[m]]
        z1=z.copy()
        if r<.6:
            for _ in range(rng.integers(0,3)):
                if keep: keep.pop(rng.integers(len(keep)))
            kp=[pat[m] for m in keep];pat2=fill(kp);M2=len(pat2)
            v=rng.normal(size=(M2,2))*1.5
            for a,m in enumerate(keep): v[a]=z[ov+2*m:ov+2*m+2]
            for a in range(len(keep),M2):   # start the new point at the best of some random places
                i,j,x=pat2[a];bb=1e9
                for _ in range(12):
                    y=rng.normal(size=2)*rng.choice([.3,1,3])+(v[rng.integers(len(keep))] if keep else 0)
                    pv=z[:3*N[0]].reshape(-1,3)@np.r_[y,1];qv=z[3*N[0]:o].reshape(-1,3)@np.r_[y,1];t=z[o:o+N[2]];h=z[o+N[2]:ov]
                    Fx=(1-t)*pv[i]+t*qv[j]-h
                    s=pv[i]-pv.min()+qv[j]-qv.min()+abs(Fx[x])+max(0,Fx.max())
                    if s<bb: bb=s;v[a]=y
            z1=np.concatenate([z[:ov],v.ravel()])
        else: pat2=pat;M2=M
        if r>.45:
            s=10**rng.uniform(-2.5,0)
            if rng.random()<.5: z1[:o]+=rng.normal(size=o)*s
            else:
                a=rng.integers(N[0]+N[1]);z1[3*a:3*a+3]+=rng.normal(size=3)*s*2
        z2,w2,c2=lm(*N,np.array(pat2,np.int64),z1,d,10**rng.uniform(-3.5,-2),60);g=w2<d*d*.1;k2=g.sum()
        if k2>=k:
            stall=0 if k2>k else stall+1
            z,w,k,good,pat=z2,w2,k2,g,pat2
        else: stall+=1
    H[int(k)]+=1
    if k>=top:
        p,q,X=fromfloat(*N,z,10**7);b=best(allmembers(p,q,X))
        if len(b)>top: top=len(b);save(N,z,b,p,q,X);print(N,'climb best',top,'of',cap,round(time.time()-t0),flush=True)
        if top==cap: break
print(N,'runs',sum(H.values()),sorted(H.items())[-5:],round(time.time()-t0),flush=True)
