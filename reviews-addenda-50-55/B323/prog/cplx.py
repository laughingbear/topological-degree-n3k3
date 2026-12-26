import numpy as np
from lp import feas
rng=np.random.default_rng(5)
def R(th): return np.array([[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]])
for trial in range(6):
    th=rng.uniform(.2,3); cW=rng.normal(size=2); j0=int(rng.integers(-3,4)); hW=R(j0*th)@cW*1.7
    out=[]
    for T in (25,200,2000):
        vs=[(R(t*th)-np.eye(2))@cW for t in range(-T,T+1) if t]
        g=[j for j in range(-15,16) if feas([],vs+[R(-j*th)@(R(-s*th)-np.eye(2))@hW for s in range(-T,T+1) if s],2)>1e-12]
        out.append((T,g))
    print(f"th={th:.3f} j0={j0}",out)
