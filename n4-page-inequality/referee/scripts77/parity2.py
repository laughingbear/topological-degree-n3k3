import random
from r77 import *
rng=random.Random(11); bad=0; tot=0; ev=0
for t in range(30):
    n=rng.randint(7,12); H=[rv(rng) for _ in range(n)]
    for k in range(n):
        q=rv(rng); r=rv(rng,10**7)
        try: s,phi,pts=tip_data(H,k,q,r)
        except Degenerate: continue
        psi=sum(1 for (c,io,inn,e,st) in pts if (e==1 and st>0) or (e==-1 and st<0))
        Nm=sum(1 for p in pts if p[1]==-1)
        tot+=1; bad+= (psi!=Nm); ev+= len(pts)%2==0
print('tips',tot,'psi!=N^-:',bad,'even #:',ev)
