# search a map on C(V,4) (freq p,q, plus point changes) with 4d+n_- > F, then stack all negative facets and recompute degree exactly
import random
from deg import *
random.seed(5)
def stackall(P,W,F,o,sgn):
    P=[r[:] for r in P];W=[r[:] for r in W];F2=[];o2={}
    for f in F:
        s=sg(det4([W[i] for i in f]))*o[f]*sgn
        if s>=0: F2.append(f);o2[f]=o[f];continue
        x=len(W); W.append([-sum(W[i][k] for i in f) for k in range(4)]); P.append(None)
        for k in range(4):
            g=f[:k]+(x,)+f[k+1:]; F2.append(g); o2[g]=o[f]   # x replaces k-th corner, keeps orientation
    return P,W,F2,o2
found=0
for V in (9,11,13,15,17):
    F=facets(V);P=pts(V,1,2);o=orient(P,F);best=None
    for tr in range(400):
        p,q=random.sample(range(1,V//2+1),2)
        W=pts(V,p,q)
        for i in random.sample(range(V),random.randint(0,5)): W[i]=[random.randint(-10**6,10**6) for _ in range(4)]
        us=[[random.randint(-10**6,10**6) for _ in range(4)] for _ in range(2)]
        ds={degree(W,F,o,u)[0] for u in us}|{degree(W,F,o,[-x for x in u])[0] for u in us}
        if len(ds)>1: continue
        d=ds.pop(); s=[sg(det4([W[i] for i in f]))*o[f] for f in F]
        sgn=1 if d>=0 else -1; nm=s.count(-sgn)
        sc=(4*abs(d)+nm-len(F),V,d,nm,sgn)
        if best is None or sc>best[0]: best=(sc,W)
    (sc,W)=best;_,_,d,nm,sgn=sc
    P2,W2,F2,o2=stackall(P,W,F,o,sgn)
    u=[random.randint(-10**6,10**6) for _ in range(4)]
    d2=degree(W2,F2,o2,u)[0];d3=degree(W2,F2,o2,[-x for x in u])[0]
    print("V0",V,"F0",len(F),"d0",d,"neg",nm,"-> V",len(W2),"F",len(F2),"d",d2,d3,"predicted",d+sgn*nm,"d/F",abs(d2)/len(F2),flush=True)
