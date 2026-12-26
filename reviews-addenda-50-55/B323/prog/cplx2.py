import numpy as np
from lp import feas
rng=np.random.default_rng(7)
def R(th): return np.array([[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]])
for trial in range(8):
    th=rng.uniform(.2,3); cW=rng.normal(size=2); hW=rng.normal(size=2)
    out=[]
    for T in (25,200,2000):
        vs=[(R(t*th)-np.eye(2))@cW for t in range(-T,T+1) if t]
        g=[j for j in range(-30,31) if feas([],vs+[R(-j*th)@(R(-s*th)-np.eye(2))@hW for s in range(-T,T+1) if s],2)>1e-12]
        out.append((T,g))
    print(f"th={th:.3f}",out)
