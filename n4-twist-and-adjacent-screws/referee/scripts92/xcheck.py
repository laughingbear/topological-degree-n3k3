"""certified lk (batch 90-91 code, copied) on P(V; r, r+1), and on R_V, Gamma_k ; compare with r(r+1)"""
import sys; sys.path.insert(0,'lk')
from lkw import screw, x, safe, Deg
import json
bad=[]; n=0; deg=[]
for V in range(5,int(sys.argv[1])+1):
    for r in range(1,V):
        if not 2*(r+1)<V: break
        P=screw(V,r,r+1)
        v=safe(x,P); n+=1
        if v is None: deg.append((V,r)); continue
        if v!=r*(r+1): bad.append((V,r,v))
        # also swapped coordinate order and the conjugate-free check of orientation: P(V; r+1, r)
        v2=safe(x,screw(V,r+1,r))
        if v2!=v: bad.append(('swap',V,r,v,v2))
print('cases',n,'Deg',deg,'mismatch',bad)
