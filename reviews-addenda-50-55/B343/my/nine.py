from nb import *
import time
rng=random.Random(9);T=Counter();t0=time.time();viol=0
base=[[t,t*t,t**3,t**4] for t in range(-3,4)]
while time.time()-t0<240:
    a=grow(base,rng); r=a and grow(a[0],rng,300)
    if r: c=Counter(r[1].values());T[tuple(c[i] for i in(3,4,5,6,7))]+=1
print(len(T),T)
