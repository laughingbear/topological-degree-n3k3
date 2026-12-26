# T7: vectors in R^6; the s^2 triples (a_i,b_j,c_(-i-j)) are triangular faces of a convex 5-shape with 4s-1 corners, no two with a common edge. Whole numbers only.
import itertools,sys
for s in range(2,9):
    a={i:(i*i,-2*i,0,1,0,0) for i in range(s)}; b={j:(j*j,0,-2*j,0,1,0) for j in range(s)}; c={z:(z*z,2*z,2*z,1,1,2) for z in range(-2*(s-1),1)}
    X=[('a',i,v) for i,v in a.items()]+[('b',j,v) for j,v in b.items()]+[('c',z,v) for z,v in c.items()]
    ok=True; mem=[]
    for i in range(s):
        for j in range(s):
            f=(1,i,j,i*i,j*j,i*j); val={(t,k):sum(x*y for x,y in zip(f,v)) for t,k,v in X}
            z={k for k,v in val.items() if v==0}; ok&=min(val.values())==0 and z=={('a',i),('b',j),('c',-i-j)}; mem.append(z)
    ok&=all(len(p&q)<2 for p,q in itertools.combinations(mem,2))
    print("s",s,"corners",len(X),"triangles",len(mem),"share of V^2 %.4f"%(len(mem)/len(X)**2),"all supporting, no common edge:",ok)
