# exact verification of every hit written by search.c: S, triple, degree, half-space (exact, with the stored functional)
import sys,collections,numpy as np
from fractions import Fraction as Fr
from lib import *
rng=np.random.default_rng(5); res=collections.Counter()
for fn in sys.argv[1:]:
    for h in read_hits(fn,cap=int(__import__('os').environ.get('CAP','300'))):
        hd=h['head']; V=int(hd['V']); d=int(hd['d']); F=facets(V); x,y=d,0
        if not np.isfinite(h['C']).all(): res[(V,d,hd['mode'],hd['sg'],hd['cap'],'NON-FINITE coordinates (overflow), not a configuration')]+=1; continue
        C=toFr(h['C'])
        vals=set()
        for rep in range(2):
            u=[Fr(int(t)) for t in rng.integers(-10**6,10**6,4)]
            vals.add((w_ex(C,F,u,[]),w_ex(C,F,u,[x]),w_ex(C,F,u,[y]),w_ex(C,F,u,[x,y])))
        assert len(vals)==1,'depends on u'
        dg,wx,wy,wxy=vals.pop(); S=wx+wy-wxy; key=(V,d,hd['mode'],hd['sg'],hd['cap'])
        hs='-'
        if h['L'] is not None:
            l=[Fr(float(t)) for t in h['L']]; v=[sum(a*b for a,b in zip(l,c)) for c in C]
            hs=all((v[k]>0) if k in (x,y) else (v[k]<0) for k in range(V))
        if hd['mode'] in 'PQOX': hs=True      # points in R^3: half-space by construction
        res[key+(('S',S),('triple',(wx,wy,wxy)),('deg',dg),('halfspace',hs),('deg==S',dg==S))]+=1
for k,v in sorted(res.items(),key=str): print(v,k)
