"""Which members and which rule groups are needed"""
import sys,itertools; from om2 import *
def go(tag,drop=(),lens=(2,3),lim=60):
    o=OM(4,3); nm=[(k,x) for x in range(3) for k in range(4)]; o.mem=[m for m,n in zip(o.mem,nm) if n not in drop]
    if lens!=(2,3):
        v0=o.violated
        o.violated=lambda M,per: [z for z in v0(M,99) if len(z[2]) in lens]
    print(tag,end=' : ',flush=True); return run(o,lim,verbose=False)
if __name__=='__main__':
    go('pair rules only',lens=(2,)); go('circle rules only',lens=(3,))
    go('without (0,0) and (3,2)',drop=((0,0),(3,2)))
    for d in [(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(3,2)]: go('without (0,0) and %s'%(d,),drop=((0,0),d),lim=45)
