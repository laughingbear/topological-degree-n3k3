# exact j-edge vectors of planar point sets (Fractions/ints)
from fractions import Fraction as Fr
from itertools import combinations
import math
def jvec(pts):
    N=len(pts); J=(N-2)//2
    E=[0]*(J+1)
    for i,j in combinations(range(N),2):
        (x1,y1),(x2,y2)=pts[i],pts[j]
        l=0
        for k in range(N):
            if k==i or k==j: continue
            x,y=pts[k]
            c=(x2-x1)*(y-y1)-(y2-y1)*(x-x1)
            assert c!=0
            if c>0: l+=1
        m=min(l,N-2-l); E[m]+=1
    return E
def chained(h,sizes,depth=Fr(1,1000),R=10**6):
    # convex h-gon (integer approx of regular), side i replaced by inward-bulging chain of sizes[i] inner points
    V=[(round(R*math.cos(2*math.pi*i/h+0.1)),round(R*math.sin(2*math.pi*i/h+0.1))) for i in range(h)]
    cx=sum(v[0] for v in V)/h; cy=sum(v[1] for v in V)/h
    pts=[(Fr(x),Fr(y)) for x,y in V]
    for i in range(h):
        P=V[i]; Q=V[(i+1)%h]; m=sizes[i]
        nx,ny=-(Q[1]-P[1]),(Q[0]-P[0])
        # orient inward
        if nx*(cx-P[0])+ny*(cy-P[1])<0: nx,ny=-nx,-ny
        for r in range(1,m+1):
            u=Fr(r,m+1)
            b=depth*u*(1-u)
            pts.append((P[0]+(Q[0]-P[0])*u+b*nx, P[1]+(Q[1]-P[1])*u+b*ny))
    return pts
def hull_size(pts):
    return jvec(pts)[0]
if __name__=="__main__":
    N=18
    for h,s in [(4,[7,0,7,0]),(4,[3,0,11,0]),(3,[15,0,0]),(3,[5,5,5]),(3,[8,7,0]),(5,[13,0,0,0,0]),(5,[7,0,6,0,0]),(5,[3,3,3,2,2]),(6,[6,0,6,0,0,0]),(4,[4,4,3,3])]:
        p=chained(h,s); print(h,s,jvec(p))
