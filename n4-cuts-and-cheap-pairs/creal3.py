import json, sys, numpy as np, itertools
from realise import realise
from shunt import Sval
import oexact
f=sys.argv[1]; seed=int(sys.argv[2]); d=json.load(open(f)); V=d["V"]; b=(V-3)//2
C,nb=realise(d["chi"],V,tries=int(sys.argv[3]),iters=9000,seed=seed); json.dump(C.tolist(),open(f"minbest_{V}_near{seed}.json","w"))
S,D,a=Sval(C,np.random.default_rng(1).normal(size=4)); print(f,"seed",seed,"wrong signs:",nb,"| float degree",D,"costs",a,"cheap:",sum(x<=b for x in a),flush=True)
for scale in (1000,3000,10000):
    Ci=np.round(C*scale).astype(int).tolist()
    if not all(oexact.det([Ci[q] for q in T])!=0 for T in itertools.combinations(range(V),4)): continue
    res=[]
    for u in ([3,-7,11,5],[-13,2,9,-4]):
        Dx=oexact.degree(Ci,u); s=1 if Dx>=0 else -1
        res.append((abs(Dx),[s*(Dx-oexact.degree([Ci[x] for x in range(V) if x not in (j,(j+1)%V)],u)) for j in range(V)]))
    print("  EXACT scale",scale,res[0],"same at second u:",res[0]==res[1],"cheap:",sum(x<=b for x in res[0][1])); print("  C =",Ci); json.dump(Ci,open(f"real_V{V}_seed{seed}.json","w")); break
