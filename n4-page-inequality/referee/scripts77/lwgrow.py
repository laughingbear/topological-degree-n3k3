import random
from r77 import *
from drive import torus
rng=random.Random(8)
for n in (11,15,21,25,31):
    H=torus(n,(n-1)//2,(n-3)//2,rng); qs=[rv(rng) for _ in H]; Hp,HE,x,N=setup(H,qs,rng)
    l=[lk_fan(HE,poly_edges([rand_G(N,k,rng) for k in range(n)])) for _ in range(6)]
    print('rec',n,'x',x,'random-W lk:',l,flush=True)
