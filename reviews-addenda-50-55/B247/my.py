# own exact checker, integers only (B247). y in Z^5 tested directly on the vectors in R^5
import json,glob,math,random,sys
from itertools import combinations
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def cr(u,v): return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def vecs(P,W,T,Q):
    return [(1,0,*p) for p in P],[(0,1,0,*q) for q in Q],[(1,t,*w) for t,w in zip(T,W)]
def null1(rows):
    "integer kernel vector of a 4x5 matrix by 4x4 minors, None if rank<4"
    def det(M):
        if len(M)==1: return M[0][0]
        return sum((-1)**i*M[0][i]*det([r[:i]+r[i+1:] for r in M[1:]]) for i in range(len(M)) if M[0][i])
    y=[(-1)**k*det([list(r[:k]+r[k+1:]) for r in rows]) for k in range(5)]
    return y if any(y) else None
def rays2(C):
    "extreme rays of {c: v.c>=0 for v in C} in the plane; interior point or None"
    R=[]
    for v in C:
        for s in (1,-1):
            c=(-s*v[1],s*v[0])
            if all(dot(u,c)>=0 for u in C): R.append(c)
    for a,b in combinations(R,2):
        na=max(map(abs,a));nb=max(map(abs,b))
        c=(a[0]*nb+b[0]*na,a[1]*nb+b[1]*na)
        if all(dot(u,c)>0 for u in C): return c
    return None
def member(V,a,x,j):
    A,B,X=V
    # plane of y's killing a,b_j,x : parametrise eta perpendicular to d, y1=-p.eta,y2=-q.eta
    p=A[a][2:];q=B[j][2:];t=X[x][1];w=X[x][2:]
    d=tuple(w[k]-t*q[k]-p[k] for k in range(3))
    if not any(d): return None
    u=[cr(d,e) for e in ((1,0,0),(0,1,0),(0,0,1))]; u=[z for z in u if any(z)][:2]
    Y=[(-dot(p,h),-dot(q,h),*h) for h in u]
    O=[v for i,v in enumerate(A) if i!=a]+[v for i,v in enumerate(B) if i!=j]+[v for i,v in enumerate(X) if i!=x]
    c=rays2([(dot(v,Y[0]),dot(v,Y[1])) for v in O])
    if c is None: return None
    y=[c[0]*s+c[1]*z for s,z in zip(*Y)]
    assert dot(y,A[a])==dot(y,B[j])==dot(y,X[x])==0 and all(dot(y,v)>0 for v in O)
    return y
def disjoint(f): return all(len({(m[i],m[k]) for m in f})==len(f) for i,k in ((0,1),(0,2),(1,2)))
def changes(V):
    A,B,X=V;out=[]
    for j in range(len(B)):
        for x,z in combinations(range(len(X)),2):
            for a in range(len(A)):
                y=null1([A[a],B[j],X[x],X[z]])
                if y is None: continue
                O=[v for i,v in enumerate(A) if i!=a]+[v for i,v in enumerate(B) if i!=j]+[v for i,v in enumerate(X) if i not in(x,z)]
                s=dot(y,O[0])
                if s and all(dot(y,v)*s>0 for v in O): out.append((a,x,z,j))
    return out
