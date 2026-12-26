# Case t = abc: views {u}+J9 and {w}+J9 over a common heptagon on J9; conditions (D) and (W).
import itertools, time
from model import *
a,b,c,x,y,z,zp = range(7)
U=7   # label of the added corner in an extension (same list used for u and for w)
base = extensions(list(range(7)), u=U)
Dsets=[frozenset({a,b,c,p,q}) for p,q in itertools.combinations([x,y,z,zp],2)]
Wsets=[(nn,frozenset({x,y,z,zp,nn})) for nn in (a,b,c)]
t=time.time(); surv=0; pairsD=0; pairsW=0; tot=0
survD_only=0; survW_only=0
for o in all_cyclic_orders(list(range(7))):
    rel=dict(zip(range(7),o))
    exts=[{frozenset(rel[q] for q in K):frozenset(rel[q] for q in P) for K,P in e.items()} for e in base]
    for eu in exts:
        for ew in exts:
            tot+=1
            okD=all(not (eu[K]&ew[K]) for K in Dsets)
            okW=True
            for nn,K in Wsets:
                Pu,Pw=eu[K],ew[K]
                if not (Pu&Pw): okW=False;break
                if not ((zp in Pu and z in Pw) or (nn in Pu and nn in Pw)): okW=False;break
            pairsD+=okD; pairsW+=okW
            if okD and okW: surv+=1
print("labellings 360, pairs checked:",tot," (D) alone:",pairsD," (W) alone:",pairsW," both:",surv, round(time.time()-t,1),"s")
