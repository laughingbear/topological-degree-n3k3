# coordinator's own construction of h1's 4 x m data and exact check with check_me.is_face (independent of h1's code)
import sys
from fractions import Fraction as F
from math import lcm
from check_me import is_face
lam=[2,3,4,9,11]; c=[1,1,1,1,1]; h=[F(1,12),F(2,3),F(1),F(17),F(9,2)]
rowcoord={1:0,2:3,3:4,4:1}
def integ(v):
    L=1
    for x in v: L=lcm(L,F(x).denominator)
    return [int(F(x)*L) for x in v]
m=int(sys.argv[1])
pts={}
for j in range(1,5):
    e=[0]*5; e[rowcoord[j]]=1; pts['b%d'%j]=e
for k in range(1,m+1): pts['c%d'%k]=integ([F(c[l])*lam[l]**k for l in range(5)])
for i in range(1-m,4): pts['a%d'%i]=integ([h[l]*F(1,lam[l])**i if i>=0 else h[l]*lam[l]**(-i) for l in range(5)])
tris=[('a%d'%(j-k),'b%d'%j,'c%d'%k) for j in range(1,5) for k in range(1,m+1)]
bad=0; used=set()
for t in tris:
    ok,why=is_face(pts,t)
    if not ok: bad+=1; print('NOT A FACE',t,why)
    used|=set(t)
off_all=all(any(l not in t for t in tris) for l in pts)
print('4 x %d:'%m, len(pts),'points', len(tris),'triangles,', 'all faces' if bad==0 else '%d bad'%bad, '| each point off some triangle (so open half-space):',off_all, '| unused points:', set(pts)-used)
