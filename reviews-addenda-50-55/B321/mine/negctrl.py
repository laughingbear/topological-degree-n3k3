import facecheck as fc, sys
from fractions import Fraction as F
from itertools import combinations
m=6
A={i:fc.integ([fc.h[r]*F(fc.g[r])**(-i) for r in range(5)]) for i in range(1-m,4)}
B={1:(1,0,0,0,0),2:(0,0,0,1,0),3:(0,0,0,0,1),4:(0,1,0,0,0)}
C={k:tuple(fc.g[r]**k for r in range(5)) for k in range(1,m+1)}
pts=[('a',i,v) for i,v in A.items()]+[('b',j,v) for j,v in B.items()]+[('c',k,v) for k,v in C.items()]
def isface(tri):
    vs=[v for t,i,v in pts if (t,i) in tri]
    rk,N=fc.nullspace(vs)
    if rk!=3: return None
    return fc.feasible([(fc.dot(N[0],v),fc.dot(N[1],v)) for t,i,v in pts if (t,i) not in tri])
faces=[tr for tr in combinations([(t,i) for t,i,_ in pts],3) if isface(set(tr))]
grid={frozenset([('a',j-k),('b',j),('c',k)]) for j in range(1,5) for k in range(1,m+1)}
print('total triangles that are 2-faces:',len(faces),' grid ones found:',sum(frozenset(f) in grid for f in faces),'of',len(grid))
# Euler-type sanity for simplicial 4-polytope: f2 = 2*f3, f0-f1+f2-f3=0 ; just print
print('non-grid faces e.g.',[f for f in faces if frozenset(f) not in grid][:5])
