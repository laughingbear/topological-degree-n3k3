import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, collections
from aff import wedge
rng=np.random.default_rng(23); res=collections.Counter(); keep=[]
def inw(Z,U,U2,s): return Z-s[0]*(U-Z)-s[1]*(U2-Z)
for trial in range(300000):
    Y,M,X,A2,B=rng.standard_normal((5,3)); t=1+rng.exponential(1,4); s=rng.exponential(1,(4,2))
    P6=B+t[1]*(inw(X,M,A2,s[1])-B); P5=P6+t[2]*(inw(Y,B,M,s[2])-P6); P4=P5+t[3]*(inw(X,M,A2,s[3])-P5)
    P=np.array([Y,M,X,A2,P4,P5,P6,B]); x,y=2,0
    a=wedge(P,y); c=wedge(P,x)        # y-slots: (2,3),(3,4),(4,5),(5,6);  x-slots: (4,5),(5,6),(6,7),(7,0)
    key=('x-slots (4,5),(6,7):',c[1][0]+c[1][2],'y-slot (5,6):',a[1][3]); res[key]+=1
    if c[1][0]==c[1][2]==a[1][3]: res[key+('then y-slot (3,4):',a[1][1],'(2,3):',a[1][0],'x-slot (7,0):',c[1][3])]+=1
    if c[1][0]==c[1][2]==a[1][3]==a[1][1] and len(keep)<5: keep.append(P)
for k,v in sorted(res.items()): print(v,k)
np.save('dist2_chain.npy',np.array(keep))
