from lp import *
import sys
rng=np.random.default_rng(77)
for w,k in (('bababa',3),('bababa',2)):
    n,b,h,G=search(w,k,80 if k==3 else 15,rng); print(w,k,n,b,h,G if h else '')
