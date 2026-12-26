# do the curves B_ax = {x(y_a(v)) = 0} (y_a = lower end of the line a in all b >= 0) cross more than twice when a2 AND b1 vary?
import numpy as np
rng=np.random.default_rng(1)
H=np.linspace(-6,6,1201)
def run(n,eps,bend_b=True):
    a2=rng.uniform(-eps,eps,2); b1=rng.uniform(-eps,eps,n) if bend_b else np.zeros(n)
    # affine (e-slope, h-slope, const); e-slope chosen so that uphill holds
    p=rng.normal(size=(2,3)); q=rng.normal(size=(n,3))*[.3,1,1]; w=rng.normal(size=(2,3))
    q[:,2]=.25*q[:,1]**2*rng.uniform(.5,2)+.3*rng.normal(size=n)
    c1=np.exp(rng.uniform(-.4,.4,2)); c2=np.exp(rng.uniform(-.4,.4,2))
    p[:,0]=rng.uniform(1,3,2); w[:,0]=rng.uniform(-3,-1,2)
    cur=[]
    for k in range(2):
        A=(c1[k]-c2[k]*b1)/(1-a2[k]*b1); B=(c2[k]-c1[k]*a2[k])/(1-a2[k]*b1)
        L=A[:,None]*p[k]+B[:,None]*q-w[k]
        if L[:,0].min()<=.05: return None
        # on line a: b = b1*y1+y2+q >=0, y1=-a2 y2-p -> y2(1-a2 b1) >= b1 p - q ; x at that point =(c1 y1+c2 y2+w); largest y2 active
        # x increases with y2, so x(y_a)=max over b of x(y_ab) = max(-L) -> E = min L ; zero: s = max over b of -(rest)/L0
        s=np.max(-(L[:,1:2]*H+L[:,2:3])/L[:,0:1],axis=0); cur.append(s)
    d=np.sign(cur[0]-cur[1]); return int(np.sum(d[1:]*d[:-1]<0))
from collections import Counter
for bb in(False,True):
    C=Counter(run(rng.integers(3,12),.6,bb) for _ in range(60000)); print(bb,sorted((k,v) for k,v in C.items() if k is not None),C[None])
