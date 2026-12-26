# sign model for a patch W of a sphere: r=4 (straight fan) : no triangle of K in W crosses an edge of K in W; r=5: every triangle of K in W is a face
import sys,time,itertools,numpy as np
from lazy import relations, perm_sign
from lib import *
from pysat.solvers import Solver
def allrel(RV,RS):
    for tgt in (1,-1):
        for x,y,z in itertools.product((1,-1),repeat=3):
            w=np.array((x,x*tgt,y,-y*tgt,z,z*tgt),dtype=np.int32)
            yield (-RV*RS*w)
def model(F,W,r,gp=True):
    W=list(W); ix={v:i for i,v in enumerate(W)}; n=len(W); S=faces(F)
    E=[tuple(sorted(ix[v] for v in f)) for f in S[1] if all(v in ix for v in f)]
    Tr=[tuple(sorted(ix[v] for v in f)) for f in S[2] if all(v in ix for v in f)]
    var,RV,RS=relations(n,r)
    ch=lambda t:(var[tuple(sorted(t))],perm_sign(t))
    cl=[]
    if r==4:
        for t in Tr:
            for e in E:
                if set(t)&set(e): continue
                five=t+e; want=[1,1,1,-1,-1]
                L=[]
                for i in range(5):
                    v,s=ch(five[:i]+five[i+1:]); L.append(v*s*(-1)**i*want[i])
                cl.append([-x for x in L]); cl.append(L)
        # facets oriented alike follows from crossings only up to the fan; add the orientation of K for tetrahedra in W
    else:
        for t in Tr:
            rest=[x for x in range(n) if x not in t]
            for p,q,s in itertools.combinations(rest,3):
                L=[]
                for (x,y) in ((p,q),(q,s),(s,p)):
                    v,g=ch(t+(x,y)); L.append(v*g)
                cl.append(L); cl.append([-x for x in L])
    return n,var,RV,RS,cl,E,Tr
def run(F,W,r,tl=100):
    n,var,RV,RS,cl,E,Tr=model(F,W,r)
    s=Solver(name='cadical195'); s.append_formula(cl)
    for a in allrel(RV,RS): s.append_formula(a.tolist())
    t=time.time(); res=s.solve(); return res,n,len(var),len(E),len(Tr),round(time.time()-t,1)
if __name__=='__main__':
    m=int(sys.argv[1]); r=int(sys.argv[2]); a0,a1,b0,b1,c0,c1=map(int,sys.argv[3:9])
    K=build(m,None)
    W=[('a',i) for i in range(a0,a1+1)]+[('b',i) for i in range(b0,b1+1)]+[('c',i) for i in range(c0,c1+1)]
    print(sys.argv[1:],run(K['F'],W,r),flush=True)
