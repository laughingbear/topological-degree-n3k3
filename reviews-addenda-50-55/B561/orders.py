from itertools import permutations
P=[(i,j) for i in range(3) for j in range(3)]
N=V=B=0
sq=[(3*i+j,3*k+j,3*i+l,3*k+l) for i in range(3) for k in range(i+1,3) for j in range(3) for l in range(j+1,3)]
for t in permutations(range(9)):
    n=all((t[a]<t[e])!=(t[b]<t[e]) for e,a,b,o in sq)
    v=all(not(min(t[a],t[b])<t[o]<max(t[a],t[b])) for e,a,b,o in sq)
    N+=n;V+=v;B+=n and v
print(N,V,B)
