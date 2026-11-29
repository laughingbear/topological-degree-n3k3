import numpy as np, itertools, math, sys
rng=np.random.default_rng(1)
def gamma(t): return np.array([math.cos(t),math.sin(t),math.cos(3*t),math.sin(3*t)])
def cyclic(V): return np.array([(-1)**i*gamma(math.pi*i/V) for i in range(V)])
def pairs(V):
    for i in range(V):
        for j in range(i+2,V):
            if (j+1)%V==i: continue
            yield i,j
def classes(C,u):
    """for each facet F_ij: coordinates of u in basis (Ci,Ci+1,Cj,Cj+1); return signed counts by orthant-pair class"""
    V=len(C); out={}
    deg=0
    for i,j in pairs(V):
        B=np.array([C[i],C[(i+1)%V],C[j],C[(j+1)%V]]).T
        D=np.linalg.det(B); c=np.linalg.solve(B,u); s=tuple((c>0).astype(int))
        if s[0]==0: s=tuple(1-x for x in s); flip=True
        else: flip=False
        out.setdefault(s,[0,0]); out[s][0]+=1; out[s][1]+= int(np.sign(D))
        if all(c>0): deg+=int(np.sign(D))
    return deg,out
def winding(P):
    a=np.arctan2(P[:,1],P[:,0]); d=np.diff(np.append(a,a[0])); d=(d+np.pi)%(2*np.pi)-np.pi
    return int(round(d.sum()/(2*np.pi)))
def pq(C,Q):
    X=C@Q; return winding(X[:,:2]),winding(X[:,2:])
def randO():
    Q,_=np.linalg.qr(rng.normal(size=(4,4))); return Q
def report(name,C,nu=3,nP=4000):
    V=len(C); u=rng.normal(size=4)
    deg,cl=classes(C,u)
    F=V*(V-3)//2
    II=cl.get((1,1,1,1),[0,0]); I=cl.get((1,1,0,0),[0,0])
    cc=sum(cl.get(k,[0,0])[0] for k in [(1,0,1,0),(1,0,0,1)])
    mixed=F-II[0]-I[0]-cc
    best=None; hist={}
    for _ in range(nP):
        p,q=pq(C,randO()); hist[abs(p*q)]=hist.get(abs(p*q),0)+1
        if best is None or abs(p*q)>abs(best[0]*best[1]): best=(p,q)
    print(f"{name}: V={V} F={F} deg={deg} 2deg={2*deg} | N_II={II[0]} (signed {II[1]}) N_I={I[0]} (signed {I[1]}) cc={cc} mixed={mixed} | max|pq|={abs(best[0]*best[1])} at {best}, (V-1)^2/4={(V-1)**2/4}")
    return deg
if __name__=="__main__":
    for V in (9,11,13,15,21):
        report(f"cyclic{V}",cyclic(V))
    M={ "V11d8":[[785,-540,22,302],[-877,414,240,55],[378,204,877,216],[-508,-392,-743,-193],[-425,-751,355,359],[331,690,-463,-448],[10,-919,11,-393],[40,852,-422,307],[596,73,86,-795],[194,-477,-566,644],[-184,827,520,-106]],
    "V12d8":[[-818,-505,-103,257],[-309,272,-237,-880],[688,-474,226,500],[580,786,-163,142],[-125,-817,390,-406],[63,-111,45,-991],[-34,-26,108,993],[-820,450,335,116],[438,-288,-850,-53],[-476,387,773,161],[-335,13,-881,333],[376,196,892,-155]],
    "V12d9":[[-1388,-2817,1013,-392],[-428,397,-410,-1495],[1841,-1250,840,2283],[534,1711,-836,709],[-92,-1174,842,-693],[155,-65,-306,-534],[749,-489,-98,1124],[-1453,949,66,-1110],[1210,-845,-1919,-329],[-959,680,1522,480],[-263,-119,-690,225],[115,225,770,-70]]}
    for k,v in M.items():
        C=np.array(v,float); 
        for r in range(2): report(k,C)
