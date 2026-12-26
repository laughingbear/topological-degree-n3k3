# single-flip moves from the double chain DC(g): find a hull-3 move and a hull-5 move with opposite change
import sys
from fractions import Fraction as Fr
from itertools import combinations
from planar import chained, jvec
def orient(p,q,r): 
    v=(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]); return (v>0)-(v<0)
def flipmoves(pts):
    N=len(pts); out=[]
    for i in range(N):
        for q,r in combinations([k for k in range(N) if k!=i],2):
            P,Q,R=pts[i],pts[q],pts[r]
            dx,dy=R[0]-Q[0],R[1]-Q[1]
            t=((P[0]-Q[0])*dx+(P[1]-Q[1])*dy)/(dx*dx+dy*dy)
            F=(Q[0]+t*dx,Q[1]+t*dy)
            for eps in [Fr(1,10**3),Fr(1,10**6)]:
                P2=(F[0]+eps*(F[0]-P[0]),F[1]+eps*(F[1]-P[1]))
                new=list(pts); new[i]=P2
                fl=0
                for a,b,c in combinations(range(N),3):
                    if i not in (a,b,c): continue
                    if orient(pts[a],pts[b],pts[c])!=orient(new[a],new[b],new[c]): fl+=1
                    if fl>1: break
                if fl==1 and all(orient(new[a],new[b],new[c])!=0 for a,b,c in combinations(range(N),3) if i in (a,b,c)):
                    out.append((i,q,r,new)); break
    return out
N=int(sys.argv[1]); g=int(sys.argv[2])
dc=chained(4,[g-2,0,N-g-2,0])
e0=jvec(dc)
d3={};d5={}
for i,q,r,new in flipmoves(dc):
    e=jvec(new); d=tuple(x-y for x,y in zip(e,e0))
    if e[0]==3: d3[d]=(i,q,r,new)
    if e[0]==5: d5[d]=(i,q,r,new)
print("N",N,"g",g,"DC",e0,"hull3 deltas",len(d3),"hull5 deltas",len(d5))
hits=[d for d in d3 if tuple(-x for x in d) in d5]
print("opposite pairs:",hits[:5])
