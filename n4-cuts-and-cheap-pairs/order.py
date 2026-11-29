import numpy as np, itertools, math, sys
from lab import cyclic
rng=np.random.default_rng(7)
def deg_poly(C,u=None):
    """degree of the vertex map on C(V,4) = (1/2) lk(Gamma,-Gamma); vectorised"""
    V=len(C)
    if u is None: u=rng.normal(size=4)
    I,J=np.triu_indices(V,2)
    keep=~((I==0)&(J==V-1)); I=I[keep]; J=J[keep]
    B=np.stack([C[I],C[(I+1)%V],C[J],C[(J+1)%V]],axis=2)   # columns
    D=np.linalg.det(B)
    c=np.linalg.solve(B,np.broadcast_to(u,(len(I),4))[...,None])[...,0]
    inside=(c>0).all(axis=1)
    return int(np.sign(D[inside]).sum()), float(np.abs(c).min())
def order(C,trials=0):
    """max number of edges of the closed polygon cut by a hyperplane through the origin (exact: planes through 3 vertices, each perturbed both ways)"""
    V=len(C); best=0
    for a,b,c in itertools.combinations(range(V),3):
        M=np.array([C[a],C[b],C[c]]); _,_,vt=np.linalg.svd(M); n=vt[3]
        s=np.sign(C@n)
        for e in itertools.product((-1,1),repeat=3):
            t=s.copy(); t[a],t[b],t[c]=e
            ch=int((t!=np.roll(t,-1)).sum())
            if ch>best: best=ch
    return best
if __name__=="__main__":
    from lab import np as _n
    M={ "V11d8":[[785,-540,22,302],[-877,414,240,55],[378,204,877,216],[-508,-392,-743,-193],[-425,-751,355,359],[331,690,-463,-448],[10,-919,11,-393],[40,852,-422,307],[596,73,86,-795],[194,-477,-566,644],[-184,827,520,-106]],
    "V12d8":[[-818,-505,-103,257],[-309,272,-237,-880],[688,-474,226,500],[580,786,-163,142],[-125,-817,390,-406],[63,-111,45,-991],[-34,-26,108,993],[-820,450,335,116],[438,-288,-850,-53],[-476,387,773,161],[-335,13,-881,333],[376,196,892,-155]],
    "V12d9":[[-1388,-2817,1013,-392],[-428,397,-410,-1495],[1841,-1250,840,2283],[534,1711,-836,709],[-92,-1174,842,-693],[155,-65,-306,-534],[749,-489,-98,1124],[-1453,949,66,-1110],[1210,-845,-1919,-329],[-959,680,1522,480],[-263,-119,-690,225],[115,225,770,-70]]}
    for V in (9,11,13):
        C=cyclic(V); d,_=deg_poly(C); o=order(C); m=o//2
        print(f"cyclic{V}: deg={d} order={o}  m(m-1)/2={m*(m-1)//2}")
    for k,v in M.items():
        C=np.array(v,float); d,_=deg_poly(C); o=order(C); m=o//2
        print(f"{k}: deg={d} order={o}  m(m-1)/2={m*(m-1)//2}")
    # random polygons: (deg, order) statistics, look for deg > m(m-1)/2
    viol=0; stats={}
    for V in (8,9,10,11,12):
        for _ in range(400):
            C=rng.normal(size=(V,4)); d,_=deg_poly(C); d=abs(d); o=order(C); m=o//2
            stats.setdefault((V,o),[0,0]); stats[(V,o)][0]+=1; stats[(V,o)][1]=max(stats[(V,o)][1],d)
            if d>m*(m-1)//2: viol+=1; print("VIOLATION",V,d,o,C.tolist())
    print("random polygons: violations",viol)
    for k in sorted(stats): print(k, "count",stats[k][0],"max|deg|",stats[k][1],"bound",(k[1]//2)*(k[1]//2-1)//2)
