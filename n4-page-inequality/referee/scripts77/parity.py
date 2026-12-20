import random
from r77 import *
rng=random.Random(9); cnt={0:0,1:0}; sums={}
for t in range(40):
    n=rng.randint(7,12); H=[rv(rng) for _ in range(n)]
    for k in range(n):
        q=rv(rng); r=rv(rng,10**7)
        try: s,phi,pts=tip_data(H,k,q,r)
        except Degenerate: continue
        cnt[len(pts)%2]+=1; si=sum(p[1] for p in pts); sums[si]=sums.get(si,0)+1
print('parity counts (even,odd):',cnt,' sum iota:',sums)
