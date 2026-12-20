import random, numpy as np
from r77 import arcs_cross_signed
rng=random.Random(1); bad=0
def onarc(x,a,b):
    # x on short arc ab iff x = la a + mu b with la,mu>0
    M=np.array([a,b]).T; sol,res,_,_=np.linalg.lstsq(M,x,rcond=None); return sol[0]>0 and sol[1]>0 and np.linalg.norm(M@sol-x)<1e-6*np.linalg.norm(x)
for _ in range(3000):
    a,b,c,d=[tuple(rng.randint(-1000,1000) for _ in range(3))+(0,) for _ in range(4)]
    r=arcs_cross_signed(a,b,c,d,(0,0,0,1))
    A,B,C,D=[np.array(v[:3],float) for v in (a,b,c,d)]
    x=np.cross(np.cross(A,B),np.cross(C,D))
    truth = (onarc(x,A,B) and onarc(x,C,D)) or (onarc(-x,A,B) and onarc(-x,C,D))
    if truth != (r!=0): bad+=1
print('bad',bad)
