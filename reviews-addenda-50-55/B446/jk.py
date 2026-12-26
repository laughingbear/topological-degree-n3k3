# sets that meet the hypotheses of K or J with all three PAIRS free: the LP must find no common heights
import numpy as np
from real import *
rng=np.random.default_rng(446); random.seed(5)
def line(x1,y1,x2,y2,x): return y1+(y2-y1)*(x-x1)/(x2-x1)
for name in 'KJ':
    tot=pf=inf=0; near=[0,0]
    for rep in range(25):
        N=400000
        pb=-rng.integers(1,20,(3,N)); pc=rng.integers(1,20,(3,N)); 
        sb,sc=rng.integers(-9,10,(2,3,N)); ob,oc=rng.integers(-60,61,(2,3,N)); t=rng.integers(-8,9,N); t3=t-rng.integers(1,9,N)
        H=lambda T:(ob-T*sb,oc-T*sc)
        hb,hc=H(t); gb,gc=H(t3)
        y1=line(pb[0],hb[0],pc[0],hc[0],0); y2=line(pb[1],hb[1],pc[1],hc[1],0)
        L=lambda b_,c_,x,HB,HC: line(pb[b_],HB[b_],pc[c_],HC[c_],x)
        # T2 below T1, tested at the inner corner on each side
        fr=np.where(pb[1]>pb[0],hb[1]<L(0,0,pb[1],hb,hc),hb[0]>L(1,1,pb[0],hb,hc))&np.where(pc[1]<pc[0],hc[1]<L(0,0,pc[1],hb,hc),hc[0]>L(1,1,pc[0],hb,hc))&(pb[0]!=pb[1])&(pc[0]!=pc[1])
        if name=='K':
            ante=fr&(pc[0]<pc[1])&(hb[0]<=L(1,0,pb[0],hb,hc))&(hc[1]<=L(0,0,pc[1],hb,hc))&(gc[1]<=L(0,0,pc[1],gb,gc)); M=[(1,1,0),(2,2,0),(3,1,1)]
        else:
            ante=fr&(pb[0]>pb[1])&(hb[0]<=L(1,2,pb[0],hb,hc))&(hc[1]<=L(0,2,pc[1],hb,hc))&(gc[1]<=L(0,2,pc[1],gb,gc)); M=[(1,1,0),(2,2,0),(1,3,1)]
        for n in np.nonzero(ante)[0][:1500]:
            b={j+1:(int(sb[j,n]),int(ob[j,n]),int(pb[j,n]),1) for j in range(3)}; c={j+1:(int(sc[j,n]),int(oc[j,n]),int(pc[j,n]),1) for j in range(3)}
            tt={0:int(t[n]),1:int(t3[n])}; r=rays(b,c,tt); m=[tri(T) for T in M]; tot+=1
            if not all(heights(r,list(p)) for p in ((m[0],m[2]),(m[1],m[2]),(m[0],m[1]))): continue
            pf+=1; ok=heights(r,m); inf+=not ok
            if ok: print('COUNTEREXAMPLE',name,b,c,tt)
        if pf>=150: break
    print(name,'hypotheses met',tot,'all pairs free',pf,'of these no common heights',inf,flush=True)
