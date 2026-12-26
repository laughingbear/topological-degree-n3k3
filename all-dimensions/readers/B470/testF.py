# (IV) spot check: hill climbing over shapes AND vectors, exact confirmation
from lib import *
import time
random.seed(4); rng=np.random.default_rng(4); t0=time.time(); best={}
def fast(K,O,C,us):
    M=C[K]; D=np.sign(np.linalg.det(M))*O
    c=np.linalg.solve(np.transpose(M,(0,2,1)),np.broadcast_to(us.T,(len(K),5,1)))
    return int((D*(c[:,:,0]>0).all(1)).sum())
while time.time()-t0<100:
    for V in(7,8,9,10):
        P=[rvec(5) for _ in range(V)] if random.random()<.6 else [[t**k for k in range(1,6)] for t in random.sample(range(-9,10),V)]
        K=hull(P)
        if K is None: continue
        KA=np.array(K); O=np.ones(len(K)); C=rng.normal(size=(V,5)); u=rng.normal(size=(1,5)); c=abs(fast(KA,O,C,u))
        for _ in range(1500):
            D=C.copy(); D[rng.integers(V)]=rng.normal(size=5); x=abs(fast(KA,O,D,u))
            if x>=c: C,c=D,x
        if c>best.get(V,0):
            Ci=[[int(round(1e6*z)) for z in r] for r in C]; e=abs(degree(K,Ci,rvec(5))); assert e==c; best[V]=c; print(V,c,flush=True)
print(best)
