# Independent exact face checker. Builds the points of the K x m grid from the data (G, c, h, rows) ONLY,
# uses no functional from the family. For each triangle: exact 2-dim annihilator of its 3 vectors (integers),
# then decides exactly whether some functional in it is > 0 on all other vectors (open half-plane test in R^2).
# Also: all vectors pairwise non-proportional, rank 3 per triangle, two triangles share <= 1 corner,
# one functional > 0 on all vectors (the sum of the triangle functionals found) => points of R^4 after the chart.
import sys; sys.path.insert(0,'/home/claude/blitzB/h1/src')
from fractions import Fraction as Fr
from math import lcm, gcd
from functools import reduce
from itertools import combinations
from exact4 import nullspace_exact
def intvec(v):
    D=reduce(lcm,[x.denominator for x in v],1); w=[int(x*D) for x in v]; g=reduce(gcd,[abs(x) for x in w]); return tuple(x//g for x in w)
def build(lam,c,h,rows,m):
    K=len(rows); P={}
    for j in range(1,K+1): P[('b',j)]=intvec([Fr(int(l==rows[j-1])) for l in range(5)])
    for k in range(1,m+1): P[('c',k)]=intvec([c[l]*lam[l]**k for l in range(5)])
    for i in range(1-m,K): P[('a',i)]=intvec([h[l]*lam[l]**(-i) for l in range(5)])
    T=[(('a',j-k),('b',j),('c',k)) for j in range(1,K+1) for k in range(1,m+1)]
    return P,T
def halfplane(vs):
    if any(v==(0,0) for v in vs): return None
    perps=[]
    for (x,y) in vs: perps+= [(-y,x),(y,-x)]
    cands=[vs[0]]+[(p[0]+q[0],p[1]+q[1]) for p,q in combinations(perps,2)]
    for s in cands:
        if all(s[0]*v[0]+s[1]*v[1]>0 for v in vs): return s
    return None
def run(lam,c,h,rows,m):
    P,T=build(lam,c,h,rows,m); keys=list(P); ok=True
    # distinct rays
    for p,q in combinations(keys,2):
        u,v=P[p],P[q]
        if all(u[a]*v[b]==u[b]*v[a] for a in range(5) for b in range(a+1,5)) and sum(x*y for x,y in zip(u,v))>0: print('same ray',p,q); ok=False
    # edge-disjoint
    for s,t in combinations(T,2):
        if len(set(s)&set(t))>1: print('share edge',s,t); ok=False
    tot=[0]*5; nf=0
    for t in T:
        M=[[Fr(x) for x in P[v]] for v in t]; B=nullspace_exact(M)
        if len(B)!=2: print('rank',t); ok=False; continue
        B=[intvec(b) for b in B]
        others=[v for v in keys if v not in t]
        vs=[(sum(a*b for a,b in zip(B[0],P[v])),sum(a*b for a,b in zip(B[1],P[v]))) for v in others]
        s=halfplane(vs)
        if s is None: print('NOT a face',t); ok=False; continue
        y=[s[0]*B[0][l]+s[1]*B[1][l] for l in range(5)]
        assert all(sum(a*b for a,b in zip(y,P[v]))==0 for v in t) and all(sum(a*b for a,b in zip(y,P[v]))>0 for v in others)
        g=reduce(gcd,[abs(x) for x in y]); y=[x//g for x in y]; tot=[a+b for a,b in zip(tot,y)]; nf+=1
    hs=all(sum(a*b for a,b in zip(tot,P[v]))>0 for v in keys)
    print('K x m = %d x %d: points %d, triangles %d, faces %d, half-space %s'%(len(rows),m,len(keys),len(T),nf,hs))
    return ok and hs and nf==len(T)
if __name__=="__main__":
    lam=[Fr(2),Fr(3),Fr(4),Fr(9),Fr(11)]; h=[Fr(1,12),Fr(2,3),Fr(1),Fr(17),Fr(9,2)]; c=[Fr(1)]*5; rows=[0,3,4,1]
    for m in [int(x) for x in sys.argv[1:]]:
        print('PASS' if run(lam,c,h,rows,m) else 'FAIL')
