# n = 2m points on the curve y = x^3 (x = -m..m, x != 0) in the projective plane: a, b, c collinear iff a+b+c = 0, never four on a line.
# v -> v v^T puts them in R^5; the square of the linear form of the line is 0 exactly on the triple, > 0 elsewhere: a strict triangular face.
import sys
for m in (5,10,20,40):
    X=[x for x in range(-m,m+1) if x]; V={x:(1,x,x**3) for x in X}
    T=[(a,b,-a-b) for a in X for b in X if a<b<-a-b and -a-b in V]
    for a,b,c in T:
        p,q=V[a],V[b]; L=(p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0])
        assert {x for x in X if sum(u*v for u,v in zip(L,V[x]))==0}=={a,b,c}
    P={frozenset(e) for t in T for e in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2]))}; assert len(P)==3*len(T)
    print('points',len(X),'edge-disjoint triangular faces in 5-space',len(T),'share of n^2 %.3f'%(len(T)/len(X)**2))
