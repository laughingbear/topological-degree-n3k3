"""F1 section 4 construction D: lk(c, q) with q = A->B->C->D, zigzag c, exact integer arithmetic after perturbation.
Computed as c^T M c' with c' = quadrilateral on -A,-B,-C,-D (lifted to (1,x))."""
import os, random; os.nice(19)
from fractions import Fraction as F
from core import *
X=100
quad=[(0,-X,1),(-X,0,-1),(X,0,-1),(0,X,1)]  # A,B,C,D
def run(k,seed,scale=4000,noise=4):
    rng=random.Random(seed)
    cv=[]
    for i in range(1,k+1):
        cv.append((F(-i),F(-i),F(-3))); cv.append((F(i,2)+F(1,4),F(2*i+1),F(3)))
    lift=lambda p: [1]+list(p)
    pts=[lift(p) for p in cv]+[[-x for x in lift(p)] for p in quad]
    P=[tuple(int(x*scale)+rng.randint(-noise,noise) for x in p) for p in pts]
    assert check_gp(P)
    n=len(P); res=set()
    for s in range(3):
        u=randu(P,seed=seed*10+s); M=build_M(P,u)
        c=list(range(2*k)); cq=list(range(2*k,2*k+4))
        res.add(int(cyc_vec(n,c)@M@cyc_vec(n,cq)))
    return res
for k in range(2,9):
    vals=[run(k,seed) for seed in range(3)]
    print(f"k={k} n=2k={2*k}: lk values over 3 perturbations x 3 u: {vals}  claimed ±{2*k-2}; fan bound for L'=4: {2*(2*k//2)}; ratio |lk|/(4n)={(2*k-2)/(8*k):.4f}",flush=True)
