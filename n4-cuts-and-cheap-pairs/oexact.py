# exact (integer) check of a map on C(V,4): degree for several integer u, and the maximal number of edges cut by a hyperplane
import itertools, sys, json
from fractions import Fraction
def det(M):
    M=[list(map(Fraction,r)) for r in M]; n=len(M); d=Fraction(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return Fraction(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n): M[r][c]-=f*M[i][c]
    return d
sg=lambda x:(x>0)-(x<0)
def degree(C,u):
    V=len(C); tot=0
    for i in range(V):
        for j in range(i+2,V):
            if (j+1)%V==i: continue
            B=[C[i],C[(i+1)%V],C[j],C[(j+1)%V]]; D=det(B); assert D!=0
            cs=[]
            for k in range(4):
                Bk=list(B); Bk[k]=u; x=det(Bk); assert x!=0; cs.append(sg(x)*sg(D))
            if all(c>0 for c in cs): tot+=sg(D)
    return tot
def cuts(C):
    V=len(C); best=0
    for tri in itertools.combinations(range(V),3):
        s=[0]*V
        for x in range(V):
            if x not in tri:
                s[x]=sg(det([C[t] for t in tri]+[C[x]])); assert s[x]!=0
        for fill in itertools.product((1,-1),repeat=3):
            t=list(s)
            for a,f in zip(tri,fill): t[a]=f
            best=max(best,sum(t[x]!=t[(x+1)%V] for x in range(V)))
    return best
if __name__=="__main__":
    C=json.loads(sys.argv[1]); V=len(C)
    assert all(det([C[a] for a in S])!=0 for S in itertools.combinations(range(V),4)), "a minor vanishes"
    us=[[3,-7,11,5],[-13,2,9,-4],[1,17,-6,-19],[-5,-3,-2,23]]
    print("V =",V,"| all 4x4 minors nonzero | degree at 4 integer u:",[degree(C,u) for u in us],"| max edges cut by a hyperplane:",cuts(C))
