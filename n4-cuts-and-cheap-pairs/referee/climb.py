#!/usr/bin/env python3
"""Referee's random local search on real maps (floating point; results are re-verified exactly by exactA.py).
  climb.py cheap V seedfile key|rand SEED SECONDS   : minimise the number of cheap pairs (ties: maximise sum of costs)
     env TARGET=d : only maps of degree d;  env OBJ=sum : maximise the sum of the pair costs instead
  climb.py cut   V CAP seedfile key|rand SEED SECONDS : maximise |degree| subject to cuts <= CAP"""
import sys, json, time, os, numpy as np
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import fast
mode=sys.argv[1]; V=int(sys.argv[2]); rest=sys.argv[3:]
if mode=="cut": CAP=int(rest.pop(0))
seedfile,key,seed,secs=rest[0],rest[1],int(rest[2]),float(rest[3])
rng=np.random.default_rng(seed); u=rng.normal(size=4); b=(V-3)//2
def norm(C): return C/np.linalg.norm(C,axis=1)[:,None]
if key=="rand": C=norm(rng.normal(size=(V,4)))
else:
    C=norm(np.array(json.load(open(seedfile))[key],float))
    while len(C)<V:      # insert a vertex near the middle of a random edge, slightly perturbed
        i=rng.integers(len(C)); p=C[i]+C[(i+1)%len(C)]+0.02*rng.normal(size=4); C=np.insert(C,i+1,p/np.linalg.norm(p),0)
def score(C):
    if fast.minminor(C)<1e-7: return None
    if mode=="cheap":
        D,a,m=fast.costs(C,u)
        if m<1e-9: return None
        T=os.environ.get("TARGET")
        pen=() if T is None else (-abs(D-int(T)),)
        if os.environ.get("OBJ")=="sum": return pen+(int(a.sum()),), (D,a.tolist())
        return pen+(-int(np.sum(a<=b)), int(a.sum()), D), (D,a.tolist())
    else:
        c=fast.cuts(C); D,m=fast.deg(C,u)
        if m<1e-9: return None
        return (-max(c-CAP,0), abs(D), -c), (D,c)
best=score(C); t0=time.time(); it=0; last=t0
print("start",best,flush=True)
while time.time()-t0<secs:
    it+=1; C2=C.copy(); k=rng.integers(1,4)
    for _ in range(k):
        i=rng.integers(V); C2[i]+=rng.normal(size=4)*10**rng.uniform(-2.5,0.3)
    C2=norm(C2); s=score(C2)
    if s is None: continue
    if s[0]>=best[0]:
        if s[0]>best[0]:
            print(f"t={time.time()-t0:.0f}s it={it} {s}",flush=True)
            json.dump(dict(V=V,score=[int(x) for x in s[0]],info=s[1],C=np.round(C2*10**6).astype(int).tolist()),open(f"runs/climb_{mode}_V{V}_s{seed}_{key}_T{os.environ.get('TARGET','x')}_{os.environ.get('OBJ','cheap')}.json","w"))
        C=C2; best=s
print("end",best,"iterations",it,flush=True)
