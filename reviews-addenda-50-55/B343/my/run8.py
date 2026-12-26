from nb import *
import time
rng=random.Random(5);T=Counter();t0=time.time()
base=[[t,t*t,t**3,t**4] for t in range(-3,4)]
assert Counter(deg(base).values())==Counter({3:7,4:7,5:7})
while time.time()-t0<60:
    r=grow(base,rng)
    if r: 
        c=Counter(r[1].values()); T[tuple(c[i] for i in(3,4,5,6))]+=1
print(T)
