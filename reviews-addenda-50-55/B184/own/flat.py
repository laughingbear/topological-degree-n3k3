# share of directions with exactly one negative coefficient, for two nearly flat tetrahedra WITHOUT near-opposite corners (FLOAT)
import numpy as np
r=np.random.default_rng(1);U=r.normal(size=(400000,4))
for name,f in (("flat square",lambda e:[[.5,0,e,1],[-.5,0,e,1],[0,.5,-e,1],[0,-.5,-e,1]]),("four corners around 0",lambda e:[[1,1,1,e],[1,-1,-1,e],[-1,1,-1,e],[-1,-1,1,e]])):
  for e in (.1,.01,.001):
    C=np.array(f(e));c=np.linalg.solve(C.T,U.T);n=(c<0).sum(0);N=C/np.linalg.norm(C,axis=1)[:,None];G=N@N.T
    print(name,e,"D=%.4f volume=%.4f"%((n==1).mean(),(n==0).mean()),"largest angle %.0f deg"%np.degrees(np.arccos(G.min())))
