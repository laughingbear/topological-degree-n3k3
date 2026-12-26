# independent exact face check: no use of the y_j. Points as integer vectors (positive rescaling).
import sys
from fractions import Fraction as F
from math import lcm
from functools import cmp_to_key
g=[2,3,4,9,11]; h=[F(1,12),F(2,3),F(1),F(17),F(9,2)]
def integ(v):
    L=1
    for x in v: L=lcm(L,F(x).denominator)
    return tuple(int(F(x)*L) for x in v)
def nullspace(rows):  # rows: list of int vectors in Q^5; return basis of {y: y.w=0}
    A=[[F(x) for x in r] for r in rows]; n=5; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; A[r]=[x/A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0: A[i]=[a-A[i][c]*b for a,b in zip(A[i],A[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; B=[]
    for f in free:
        y=[F(0)]*n; y[f]=F(1)
        for i,c in enumerate(piv): y[c]=-A[i][f]
        B.append(y)
    return r,B
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def feasible(normals):
    # exists (u,v) with n.(u,v)>0 for all n in normals (2D, exact)?
    if any(a==0 and b==0 for a,b in normals): return False
    rays=[]
    for a,b in normals: rays+= [(-b,a),(b,-a)]
    def half(p): return 0 if (p[1]>0 or (p[1]==0 and p[0]>0)) else 1
    def cmp(p,q):
        if half(p)!=half(q): return half(p)-half(q)
        cr=p[0]*q[1]-p[1]*q[0]; return -1 if cr>0 else (1 if cr<0 else 0)
    rays.sort(key=cmp_to_key(cmp))
    cands=[]
    for i in range(len(rays)):
        p,q=rays[i],rays[(i+1)%len(rays)]
        cands.append((p[0]+q[0],p[1]+q[1]))
        # also normalized-free bisector variants to be safe when |p|!=|q|: sums with weights
    cands+= [(1,0),(0,1),(-1,0),(0,-1)]
    for u,v in cands:
        if all(a*u+b*v>0 for a,b in normals): return True
    return False
def run(m):
    A={i:integ([h[r]*F(g[r])**(-i) for r in range(5)]) for i in range(1-m,4)}
    B={1:(1,0,0,0,0),2:(0,0,0,1,0),3:(0,0,0,0,1),4:(0,1,0,0,0)}
    C={k:tuple(g[r]**k for r in range(5)) for k in range(1,m+1)}
    pts=[('a',i,v) for i,v in A.items()]+[('b',j,v) for j,v in B.items()]+[('c',k,v) for k,v in C.items()]
    assert len(set(tuple(F(x,sum(v)) for x in v) for _,_,v in pts))==len(pts), 'rays not distinct'
    assert all(sum(v)>0 for _,_,v in pts)  # (1,1,1,1,1) >0: open half-space
    bad=[]
    for j in range(1,5):
        for k in range(1,m+1):
            tri=[('a',j-k),('b',j),('c',k)]
            rk,N=nullspace([A[j-k],B[j],C[k]])
            if rk!=3: bad.append((j,k,'rank',rk)); continue
            normals=[(dot(N[0],v),dot(N[1],v)) for t,i,v in pts if (t,i) not in tri]
            if not feasible(normals): bad.append((j,k))
    return len(pts),bad
for m in map(int,sys.argv[1:]):
    n,bad=run(m); print('m',m,'points',n,'triangles',4*m,'non-faces',bad,flush=True)
