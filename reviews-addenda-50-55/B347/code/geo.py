# exact helpers: faces {i,j,k} of a set of vectors in R^5, as open cones of linear functions
from fractions import Fraction as F
def null(rows,n=5):
    M=[[F(a) for a in r] for r in rows]; piv=[]; r=0
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; d=M[r][c]; M[r]=[a/d for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                e=M[i][c]; M[i]=[a-e*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    out=[]
    for c in range(n):
        if c in piv: continue
        v=[F(0)]*n; v[c]=F(1)
        for i,p in enumerate(piv): v[p]=-M[i][c]
        out.append(v)
    return out
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
def cone(cons):
    """open cone {s in Q^2: c.s>0 for all c}; returns two border rays (lo,hi) counterclockwise or None"""
    cand=[]
    if any(c[0]==0 and c[1]==0 for c in cons): return None
    for c in cons:
        for r in ((-c[1],c[0]),(c[1],-c[0])):
            if all(dot(d,r)>=0 for d in cons): cand.append(r)
    u=[]
    for r in cand:
        if not any(cr(r,s)==0 and dot(r,s)>0 for s in u): u.append(r)
    if len(u)!=2: return None
    a,b=u
    if cr(a,b)==0: # half plane
        m=next(c for c in cons)
        if not all(dot(d,m)>0 for d in cons): return None
        return (a,b) if cr(a,m)>0 else (b,a)
    if cr(a,b)<0: a,b=b,a
    m=(a[0]+b[0],a[1]+b[1])
    return (a,b) if all(dot(d,m)>0 for d in cons) else None
def face(V,t):
    N=null([V[i] for i in t])
    if len(N)!=2: return None
    cons=[(dot(N[0],w),dot(N[1],w)) for i,w in enumerate(V) if i not in t]
    c=cone(cons)
    if c is None: return None
    return [[r[0]*x+r[1]*y for x,y in zip(*N)] for r in c]
