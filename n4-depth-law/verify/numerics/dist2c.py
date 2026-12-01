import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, collections
from aff import wedge
rng=np.random.default_rng(22); res=collections.Counter()
def inw(Z,U,U2,s): return Z-s[0]*(U-Z)-s[1]*(U2-Z)
for trial in range(200000):
    Y,M,X,A2,B=rng.standard_normal((5,3)); t=1+rng.exponential(1,4); s=rng.exponential(1,(4,2))
    P4=A2+t[0]*(inw(Y,B,M,s[0])-A2); P6=B+t[1]*(inw(X,M,A2,s[1])-B); P5=P6+t[2]*(inw(Y,B,M,s[2])-P6)
    P=np.array([Y,M,X,A2,P4,P5,P6,B]); x,y=2,0
    a=wedge(P,y); c=wedge(P,x)        # y-slots: (2,3),(3,4),(4,5),(5,6);  x-slots: (4,5),(5,6),(6,7),(7,0)
    if a[1][1]==a[1][3] and a[1][1] in '+-':      # edges (3,4),(5,6) cross W_y with the same sign
        e=np.cross(Y-X,[0.3,0.5,0.8]); 
        res[('y-slots (3,4),(5,6):',a[1][1]*2,'| x-slots (4,5),(6,7):',c[1][0]+c[1][2])]+=1
for k,v in sorted(res.items()): print(v,k)
