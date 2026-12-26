from srch import *
from real import test
import sys
x=np.array([0.30426310364718456,0.08540596979027218,-0.006664906021738466,-0.02968612204199217])
rec={}
def go(ks,x):
    for k in ks:
        P=Prob(2*k-9,k,o=1,sg=1); x,b=opt(P,x,it=100000,tm=4,step=.02)
        if b[0]<=0: x,b=opt(P,x,it=100000,tm=15,step=.05,seed=1)
        t=test(k,x.tolist()) if b[0]>0 else None
        print(k,'V',2*k,b[0],x.tolist(),t and (t[0],t[1],t[3]),flush=True)
        if b[0]<=0: break
go(range(20,10,-1),x); go(range(21,42),x)
