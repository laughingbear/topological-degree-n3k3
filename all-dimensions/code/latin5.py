# order V^2 triangular faces, no two sharing an edge, in dimension 5 (vectors in R^6). exact.
# vectors: a_x=(x^2,-2x,0,1,0,0), b_y=(y^2,0,-2y,0,1,0), c_z=(z^2,2z,2z,1,1,2); functional (1,i,j,i^2,j^2,ij)
import itertools
from exact import det
for n in (3,5,8,12,20):
    A=[(x*x,-2*x,0,1,0,0) for x in range(n)];B=[(y*y,0,-2*y,0,1,0) for y in range(n)];C=[(z*z,2*z,2*z,1,1,2) for z in range(-2*(n-1),1)]
    X=[('a',x,A[x]) for x in range(n)]+[('b',y,B[y]) for y in range(n)]+[('c',z,C[z+2*(n-1)]) for z in range(-2*(n-1),1)]
    mem=[];used=set()
    for i in range(n):
        for j in range(n):
            f=(1,i,j,i*i,j*j,i*j);v=[(k,s,sum(p*q for p,q in zip(f,w))) for k,s,w in X]
            assert min(t for _,_,t in v)>=0
            z=[(k,s) for k,s,t in v if t==0];assert z==[('a',i),('b',j),('c',-i-j)];
            for e in itertools.combinations(z,2): assert e not in used;used.add(e)
            mem.append(z)
    # all vectors on one side: functional (1,i,j,..) summed is positive everywhere ; rank 6; every vector is extreme (it is a zero alone of some sum)
    V=len(X);print(n,'V',V,'members',len(mem),'V^2/members',V*V/len(mem),'rank6',any(det([w for _,_,w in S])!=0 for S in itertools.islice(itertools.combinations(X[::2],6),4000)))
