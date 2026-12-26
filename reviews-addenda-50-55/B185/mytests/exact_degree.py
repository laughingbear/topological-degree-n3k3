# Own exact test (whole numbers) of the Lean definition of the degree, independent of checks/degree_definition.py.
# 1. "Looking from a point c": corner p goes to p - c. If c is inside the shape the degree must be +-1 (always the same
#    sign), if c is outside it must be 0.   2. Independence of the counting point for random maps.
# 3. Moving the corners to a nearby point keeps facets and degree (simplicial shape with corners NOT in general position:
#    the cross-polytope, 8 corners, any 4 opposite pairs give 5 dependent vectors).
import random, itertools
from fractions import Fraction as Fr
def det(M):
    M=[[Fr(x) for x in r] for r in M]; n=len(M); d=Fr(1)
    for k in range(n):
        p=next((i for i in range(k,n) if M[i][k]!=0),None)
        if p is None: return Fr(0)
        if p!=k: M[k],M[p]=M[p],M[k]; d=-d
        d*=M[k][k]
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            if f: M[i]=[a-f*b for a,b in zip(M[i],M[k])]
    return d
s=lambda x:(x>0)-(x<0)
def facets(P):
    X=[[*p,1] for p in P]; w=[sum(c) for c in zip(*X)]; out=[]
    for t in itertools.combinations(range(len(X)),4):
        S={s(det([X[i] for i in t]+[X[k]])) for k in range(len(X)) if k not in t}
        if S in({1},{-1}): out.append((t,s(det([X[i] for i in t]+[w]))))
    return out
def cov(T,z):
    D=det(T); assert D
    q=[det(T[:k]+[z]+T[k+1:]) for k in range(4)]; assert all(q)
    return s(D) if all(s(x)==s(D) for x in q) else 0
deg=lambda F,C,z:sum(o*cov([C[i] for i in t],z) for t,o in F)
random.seed(185); R=lambda m:[random.randint(-m,m) for _ in range(4)]
ins=set(); out=set(); nz=0
for trial in range(25):
    n=random.randint(5,9); P=[R(1000) for _ in range(n)]; F=facets(P)
    c=[Fr(sum(x),n)+Fr(random.randint(1,9),1000) for x in zip(*P)]          # near the centre: inside
    ins|={deg(F,[[a-b for a,b in zip(p,c)] for p in P],R(10**6)) for _ in range(3)}
    out|={deg(F,[[a-b for a,b in zip(p,[5000,1,2,3])] for p in P],R(10**6)) for _ in range(3)}
    C=[R(1000) for _ in P]; v={deg(F,C,R(10**6)) for _ in range(8)}; assert len(v)==1; nz+=v!={0}
print("look from inside:",ins," from outside:",out," random maps with degree != 0:",nz,"of 25, never dependent on z")
E=[[sg*(i==j)*1000 for j in range(4)] for i in range(4) for sg in(1,-1)]
F=facets(E); G=facets([[a+b for a,b in zip(p,R(9))] for p in E])
print("cross-polytope facets",len(F),"after a small move the same facets and signs:",sorted(F)==sorted(G))
print("5 dependent vectors before the move:",det([[*E[i],1] for i in(0,1,2,3,4)])==0)
