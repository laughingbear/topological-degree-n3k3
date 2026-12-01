import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# Affine form.  V points P_k in R^3 (closed polygon).  C'_k=(P_k,1) lies in a half-space (deg 0).
# om_x := link degree of x for C' ; claim: om_x = signed number of crossings of the polygon through the
# opposite wedge W_x at corner x.  For C = C' with x,y negated ({x,y} is then a half-space set):
#    deg(C) = -(om_x + om_y - om_xy)   (twist formula).
import sys, json, time, itertools, collections, numpy as np
from ep import tools
from fr import deg
def lift(P): return np.hstack([P,np.ones((len(P),1))])
def wedge(P,x):
    """signed crossings of edges (j,j+1), j=x+2..x-3, through the wedge {X - s(A-X) - t(B-X): s,t>0}, A,B = neighbours"""
    V=len(P); X=P[x]; A=P[(x-1)%V]-X; B=P[(x+1)%V]-X; n=np.cross(A,B); tot=0; pat=[]
    for i in range(2,V-2):
        j=(x+i)%V; p,q=P[j]-X,P[(j+1)%V]-X; a,b_=p@n,q@n
        if a*b_<0:
            z=p+(q-p)*(a/(a-b_)); c=np.linalg.lstsq(np.array([A,B]).T,z,rcond=None)[0]
            if c[0]<0 and c[1]<0: s=int(np.sign(b_-a)); tot+=s; pat.append('+' if s>0 else '-'); continue
        pat.append('.')
    return tot,''.join(pat)
if __name__=="__main__":
    rng=np.random.default_rng(3); bad=0; n=0; rel=set()
    for V in (8,9,10,11,12,13):
        for t in range(40):
            P=rng.standard_normal((V,3)); C,V_,d,w,hs,sg,F,S=tools(lift(P))
            for x in range(V):
                n+=1; a=w((x,)); b_,_=wedge(P,x)
                if abs(a)!=abs(b_): bad+=1
                if b_: rel.add(a//b_ if a%b_==0 else None)
            # twist formula in affine form
            x,y=0,int(rng.integers(3,V-2)); C2=lift(P); C2[[x,y]]*=-1
            dd=deg(C2,rng); S2=w((x,))+w((y,))-w((x,y))
            if dd!=-S2: bad+=1000
    print('vertices tested',n,'mismatches',bad,'ratio link-degree/wedge-count:',rel)
