import numpy as np, sys
from lp import feas, mpow
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
T=25
def count(GW,cW,hW,J=range(-30,31),tol=1e-9):
    vs=[(mpow(GW,t)-np.eye(2))@cW for t in range(-T,T+1) if t]
    good=[]
    for j in J:
        Gj=mpow(GW,-j)
        ws=[Gj@(mpow(GW,-s)-np.eye(2))@hW for s in range(-T,T+1) if s]
        if feas([],vs+ws,2)>tol: good.append(j)
    return good
def rot(r,th): return r*np.array([[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]])
types={
 'diag mu<1<rho': lambda: np.diag([rng.uniform(.3,.95),rng.uniform(1.05,3)]),
 'diag 1<mu<rho': lambda: np.diag(sorted(rng.uniform(1.05,3,2))),
 'diag mu<rho<1': lambda: np.diag(sorted(rng.uniform(.3,.95,2))),
 'neg -m,rho':   lambda: np.diag([-rng.uniform(.3,3),rng.uniform(.3,3)]),
 'neg -1,rho':   lambda: np.diag([-1.0,rng.uniform(.3,3)]),
 'both neg':     lambda: np.diag([-rng.uniform(.3,3),-rng.uniform(.3,3)]),
 'jordan mu>0':  lambda: (lambda m: np.array([[m,0],[1,m]]))(rng.uniform(.3,3)),
 'jordan mu<0':  lambda: (lambda m: np.array([[m,0],[1,m]]))(-rng.uniform(.3,3)),
 'complex r!=1': lambda: rot(rng.uniform(.5,2),rng.uniform(.2,3)),
 'complex r=1':  lambda: rot(1.0,rng.uniform(.2,3)),
 'scalar mu':    lambda: rng.uniform(.3,3)*np.eye(2),
}
if __name__=="__main__":
 for name,mk in types.items():
      mx=0; hist={}
      for trial in range(40):
          GW=mk(); cW=rng.normal(size=2); j0=int(rng.integers(-5,6))
          hW=mpow(GW,j0)@(np.diag(np.exp(rng.normal(scale=.3,size=2)))@cW if trial%2 else cW)
          g=count(GW,cW,hW); hist[len(g)]=hist.get(len(g),0)+1; mx=max(mx,len(g))
      print(f"{name:15s} max #j = {mx}  hist {dict(sorted(hist.items()))}")
