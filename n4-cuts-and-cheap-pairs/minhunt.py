# hunt for a counterexample to (T2-adj): a real map on C(V,4) with EVERY neighbouring-pair cost >= b+1
import numpy as np, sys, json, time, glob
from shunt import Sval
V=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); b=(V-3)//2
def score(C,u):
    S,D,a=Sval(C,u); cheap=sum(x<=b for x in a); return (-cheap, S - 3*sum(max(0,b+1-x) for x in a)), (S,D,a)
ST=[np.array(json.load(open(f)),float) for f in glob.glob("bestS_1[24]_*.json")+glob.glob("map_Sprime*.json")+glob.glob(f"minbest_{V}_*.json")]
ST=[C/np.linalg.norm(C,axis=1,keepdims=True) for C in ST if len(C)<=V]
best=None; t0=time.time()
while time.time()-t0<T:
    C=ST[rng.integers(len(ST))].copy()
    while len(C)<V:
        i=rng.integers(len(C)); C=np.insert(C,i+1,(C[i]+C[(i+1)%len(C)])/2+0.5*rng.normal(size=4),0)
    u=rng.normal(size=4)
    try: cur,info=score(C,u)
    except Exception: continue
    temp=1.0
    for it in range(4000):
        if time.time()-t0>T: break
        C2=C.copy(); k=rng.integers(V); r=rng.random()
        if r<0.04: C2[k]=rng.normal(size=4)
        elif r<0.15: C2[k]=C2[k]+rng.normal()*C2[rng.integers(V)]
        else: C2[k]+=rng.normal(size=4)*rng.choice([0.003,0.01,0.03,0.1,0.3])
        try: c2,i2=score(C2,u)
        except Exception: continue
        v1=cur[0]*4+cur[1]*0.5; v2=c2[0]*4+c2[1]*0.5
        if v2>=v1 or rng.random()<np.exp((v2-v1)/temp): C,cur,info=C2,c2,i2
        temp=max(0.05,temp*0.9992)
        if best is None or cur>best:
            best=cur; json.dump(C.tolist(),open(f"minbest_{V}_{sys.argv[3]}.json","w"))
            print(f"V={V} b={b}: cheap pairs {-cur[0]}  S={info[0]} deg {info[1]} a={info[2]}",flush=True)
print("done",V,"fewest cheap pairs:",-best[0])
