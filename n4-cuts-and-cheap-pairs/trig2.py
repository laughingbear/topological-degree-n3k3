import numpy as np, sys, time
from trig import basis, degA
rng=np.random.default_rng(5)
k=int(sys.argv[1]); secs=float(sys.argv[2]); N=16*k+1; Bm=basis(k,N); u=rng.normal(size=4)
A=np.zeros((4,2*k+1)); A[0,2*k-1]=1; A[1,2*k]=1; A[2,2*k-3]=1; A[3,2*k-2]=1   # (cos kt, sin kt, cos (k-1)t, sin (k-1)t)
d=degA(A,Bm,u); 
if d<0: A[0]*=-1; d=-d
start=d; t0=time.time(); top=d; moves=0
while time.time()-t0<secs:
    step=rng.choice([0.02,0.1,0.3,0.8])
    A2=A+step*rng.normal(size=A.shape)*(rng.random(A.shape)<0.4)
    d2=degA(A2,Bm,u)
    if d2 is not None and d2>=d-(rng.random()<0.02):   # mostly non-decreasing, rare downhill step
        A,d=A2,d2; moves+=1; top=max(top,d)
print(f"k={k}: start (torus curve) deg={start}=k(k-1)/2={k*(k-1)//2}; highest reached in {moves} accepted moves: {top}")
