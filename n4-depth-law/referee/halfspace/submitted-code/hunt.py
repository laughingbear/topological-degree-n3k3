# hill-climb over maps on C(V,4) for a large gap 2*deg - W  (W = best product of two winding numbers).  STOP file ends it.
import sys, os, json, time, numpy as np
from fr import *
V=int(sys.argv[1]); seed=int(sys.argv[2]); T=float(sys.argv[3]); start=sys.argv[4] if len(sys.argv)>4 else 'rnd'
rng=np.random.default_rng(seed); t0=time.time()
def ev(C):
    d=deg(C,rng)
    if d<0: C=C.copy(); C[:,0]*=-1; d=-d
    w,ab,m=W(C,rng); return (2*d-w,d),(d,w,ab,m),C
def newstart():
    if start!='rnd':
        C=np.array(json.load(open('maps.json'))[start],float)
    else:
        best=None
        for _ in range(300):
            C=rng.standard_normal((V,4)); d=abs(deg(C,rng))
            if best is None or d>best[0]: best=(d,C)
        C=best[1]
    return C/np.linalg.norm(C,axis=1)[:,None]
rec=None
while time.time()-t0<T and not os.path.exists('STOP'):
    C=newstart(); s,info,C=ev(C); stall=0
    print(f"start V={V} seed={seed} gap={s[0]} (deg,W,ab,maxmu)={info}",flush=True)
    while stall<400 and time.time()-t0<T and not os.path.exists('STOP'):
        C2=C.copy(); k=rng.integers(V); C2[k]+=rng.choice([0.6,0.2,0.07,0.02])*rng.standard_normal(4); C2[k]/=np.linalg.norm(C2[k])
        try: s2,info2,C2=ev(C2)
        except Exception as e: continue
        if s2>s:
            stall=0; print(f"t={time.time()-t0:.0f} gap={s2[0]} (deg,W,ab,maxmu)={info2}",flush=True)
            if rec is None or s2>rec[0]:
                rec=(s2,info2); print("REC",json.dumps({'V':V,'gap':int(s2[0]),'deg':int(info2[0]),'W':int(info2[1]),'maxmu':int(info2[3]),'C':np.round(C2*1e6).astype(int).tolist()}),flush=True)
        else: stall+=1
        if s2>=s: C,s,info=C2,s2,info2
    if start!='rnd' : start='rnd'
print("END",rec,flush=True)
