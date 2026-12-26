import sys; from om2 import *
print('leave out one member (k,x):')
import contextlib,io
full=None; o=OM(4,3); names=[(k,x) for x in range(3) for k in range(4)]; keep=o.mem[:]; 
for i,(k,x) in enumerate(names):
    if (3-k,2-x)<(k,x): continue       # the reversal does the rest
    o=OM(4,3); o.mem=keep[:i]+keep[i+1:]; print((k,x),end=' ',flush=True); run(o,60,verbose=False)
