import sys, random; sys.path.insert(0,'/home/claude/review83/rev'); sys.path.insert(0,'/home/claude/review83/a47/code/lib')
from mylib import *
import rq
r=random.Random(1)
# det check
for _ in range(200):
    a,b,c,d=[tuple(r.randint(-50,50) for _ in range(4)) for _ in range(4)]
    assert D4(a,b,c,d)==rq.det4(a,b,c,d)
print('det4 agrees')
# Hopf link: circles in planes x3=x4=0 and x1=x2=0 (as polygons: squares)
A=[(1,0,0,0),(0,1,0,0),(-1,0,0,0),(0,-1,0,0)]
A=[(10*a+r.randint(-1,1),10*b+r.randint(-1,1),r.randint(-1,1),r.randint(-1,1)) for (a,b,_,_) in A]
B=[(r.randint(-1,1),r.randint(-1,1),10*a+r.randint(-1,1),10*b+r.randint(-1,1)) for (a,b,_,_) in [(1,0,0,0),(0,1,0,0),(-1,0,0,0),(0,-1,0,0)]]
for p in [(3,5,7,11),(-2,9,1,4),(5,-3,-8,2)]:
    print('mine',lk(A,B,p),lk(B,A,p),'rq',rq.lk(A,B,p),rq.lk(B,A,p))
# random polygons: compare lk mine vs rq and symmetry
for t in range(5):
    H=[tuple(r.randint(-10**6,10**6) for _ in range(4)) for _ in range(9)]
    K=[tuple(r.randint(-10**6,10**6) for _ in range(4)) for _ in range(7)]
    p1=tuple(r.randint(-10**6,10**6) for _ in range(4)); p2=tuple(r.randint(-10**6,10**6) for _ in range(4))
    print(lk(H,K,p1),lk(H,K,p2),lk(K,H,p1),rq.lk(H,K,p1))
