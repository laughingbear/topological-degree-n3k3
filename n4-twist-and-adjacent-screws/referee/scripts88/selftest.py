import sys,random,itertools; sys.path.insert(0,'/home/claude/review88/rev')
from core import *
r=random.Random(1)
def perm_det(m):
    s=0
    for p in itertools.permutations(range(4)):
        inv=sum(1 for i in range(4) for k in range(i+1,4) if p[i]>p[k])
        t=(-1)**inv
        for i in range(4): t*=m[i][p[i]]
        s+=t
    return s
for _ in range(2000):
    m=[tuple(r.randint(-50,50) for _ in range(4)) for _ in range(4)]
    assert det4(m)==perm_det(m)
print('det4 ok')
# Hopf link: circles (cos t, sin t,0,0) and (0,0,cos t, sin t), as hexagons
import math
def poly(f,n,M=10**6): return [tuple(int(round(M*c)) for c in f(2*math.pi*k/n)) for k in range(n)]
C1=poly(lambda t:(math.cos(t),math.sin(t),0.001*math.cos(3*t),0.0013*math.sin(2*t)),6)
C2=poly(lambda t:(0.0011*math.sin(2*t),0.0007*math.cos(t),math.cos(t),math.sin(t)),6)
print('Hopf lk(C1,C2)=',lk(C1,C2),' lk(C2,C1)=',lk(C2,C1))
# symmetry and cone-point independence on random polygons
bad=0
for _ in range(200):
    n1,n2=r.randint(3,9),r.randint(3,9)
    K=[tuple(r.randint(-10**6,10**6) for _ in range(4)) for _ in range(n1)]
    L=[tuple(r.randint(-10**6,10**6) for _ in range(4)) for _ in range(n2)]
    v=lk(K,L,random.Random(1)); w=lk(K,L,random.Random(2)); u=lk(L,K,random.Random(3))
    if not (v==w==u): bad+=1
print('random symmetric/cone-indep failures:',bad)
