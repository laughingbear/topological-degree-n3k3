# hunt for real maps with large S = sum of neighbouring-pair costs (statement S': S <= V(b+1)-1)
import numpy as np, sys, json, time, glob
from order import deg_poly
from lab import cyclic
def Sval(C,u):
    V=len(C); D=deg_poly(C,u)[0]; s=1 if D>=0 else -1
    a=[s*(D-deg_poly(np.delete(C,[j,(j+1)%V],0),u)[0]) for j in range(V)]
    return sum(a),abs(D),a
SEEDS={"V11d8":[[785,-540,22,302],[-877,414,240,55],[378,204,877,216],[-508,-392,-743,-193],[-425,-751,355,359],[331,690,-463,-448],[10,-919,11,-393],[40,852,-422,307],[596,73,86,-795],[194,-477,-566,644],[-184,827,520,-106]],
"V12d8":[[-818,-505,-103,257],[-309,272,-237,-880],[688,-474,226,500],[580,786,-163,142],[-125,-817,390,-406],[63,-111,45,-991],[-34,-26,108,993],[-820,450,335,116],[438,-288,-850,-53],[-476,387,773,161],[-335,13,-881,333],[376,196,892,-155]],
"V12d9":[[-1388,-2817,1013,-392],[-428,397,-410,-1495],[1841,-1250,840,2283],[534,1711,-836,709],[-92,-1174,842,-693],[155,-65,-306,-534],[749,-489,-98,1124],[-1453,949,66,-1110],[1210,-845,-1919,-329],[-959,680,1522,480],[-263,-119,-690,225],[115,225,770,-70]]}
if __name__=="__main__":
    V=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); b=(V-3)//2; lim=V*(b+1)-1
    if V==0:
        for k,v in SEEDS.items(): print(k,Sval(np.array(v,float),rng.normal(size=4)))
        for W in (9,11,13): print("cyclic",W,Sval(cyclic(W),rng.normal(size=4)))
        sys.exit()
    ST=[np.array(v,float) for v in SEEDS.values() if len(v)<=V]+[cyclic(W) for W in range(9,V+1,2)]
    for f in glob.glob(f"bestS_{V}_*.json")+glob.glob(f"satmap_{V}_*.json"): ST.append(np.array(json.load(open(f)),float))
    ST=[C/np.linalg.norm(C,axis=1,keepdims=True) for C in ST]
    best=-99; t0=time.time()
    while time.time()-t0<T:
        C=ST[rng.integers(len(ST))].copy()
        while len(C)<V:
            i=rng.integers(len(C)); C=np.insert(C,i+1,(C[i]+C[(i+1)%len(C)])/2+0.3*rng.normal(size=4),0)
        u=rng.normal(size=4)
        try: cur=Sval(C,u)
        except Exception: continue
        temp=0.5
        for it in range(2500):
            if time.time()-t0>T: break
            C2=C.copy(); k=rng.integers(V); r=rng.random()
            if r<0.05: C2[k]=rng.normal(size=4)
            elif r<0.2: C2[k]=C2[k]+rng.normal()*C2[rng.integers(V)]
            else: C2[k]+=rng.normal(size=4)*rng.choice([0.003,0.01,0.03,0.1,0.3])
            try: c2=Sval(C2,u)
            except Exception: continue
            if c2[0]>=cur[0] or rng.random()<np.exp((c2[0]-cur[0])/temp): C,cur=C2,c2
            temp=max(0.04,temp*0.999)
            if cur[0]>best:
                best=cur[0]; json.dump(C.tolist(),open(f"bestS_{V}_{sys.argv[3]}.json","w"))
                print(f"V={V}: S={cur[0]} (limit {lim}) deg {cur[1]} a={cur[2]}",flush=True)
    print("done V",V,"seed",sys.argv[3],"best S",best,"limit",lim)
