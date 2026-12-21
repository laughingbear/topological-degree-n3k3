"""Lemma T sanity: closed polygons with disjoint torus projections, arbitrary rho; lk vs a*d (certified-float lk code)."""
import sys; sys.path.insert(0,'lk')
import numpy as np, math
from lkw import Poly, lk
def poly(N, a, b, sh1, sh2, rho_fun, reps=1):
    X=[]
    for j in range(N):
        t=2*math.pi*j/N
        R=math.exp(rho_fun(t))   # |z|/|w|
        nz=R/math.sqrt(1+R*R); nw=1/math.sqrt(1+R*R)
        X.append((nz*math.cos(a*t+sh1),nz*math.sin(a*t+sh1),nw*math.cos(b*t+sh2),nw*math.sin(b*t+sh2)))
    return X
def P(X,off): return Poly(np.array(X),[(4*j+off,0) for j in range(len(X))],10**9)
tests=[((1,2),(2,4),0.5,0.3),((1,2),(1,2),math.pi,math.pi),((3,1),(3,1),0.7,1.3),((1,0),(2,0),0.0,1.0),
       ((2,-1),(-2,1),0.3,0.9),((0,1),(0,3),1.0,0.2),((2,3),(4,6),0.4,0.1)]
for (a,b),(c,d),s1,s2 in tests:
    K=poly(400,a,b,0,0,lambda t:1.5*math.sin(3*t)+0.3)
    L=poly(400,c,d,s1,s2,lambda t:-1.0+2*math.cos(5*t))
    print((a,b),(c,d),'lk=',lk(P(K,1),P(L,3)),'a*d=',a*d,'b*c=',b*c)
