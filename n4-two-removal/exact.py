# exact (integer) check of degree and neighbouring-pair costs for an integer map on C(V,4)
import json, sys, itertools
from fractions import Fraction
def det(M):
    n=len(M)
    if n==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n) if M[0][j])
def cyc_facets(labels):
    n=len(labels); F=set()
    for i in range(n):
        for j in range(n):
            a={i,(i+1)%n,j,(j+1)%n}
            if len(a)==4: F.add(tuple(sorted(labels[x] for x in a)))
    return sorted(F)
def deg(C,labels,u,Vfull):
    # moment-curve orientation with exact rationals
    P={x:[Fraction(x+1,Vfull)**k for k in range(1,5)] for x in labels}
    cen=[sum(P[x][k] for x in labels)/len(labels) for k in range(4)]
    tot=0
    for G in cyc_facets(labels):
        e=det([[P[x][k]-cen[k] for k in range(4)] for x in G]); assert e!=0
        M=[C[x] for x in G]; d=det(M); assert d!=0
        xs=[det([u if r==i else M[r] for r in range(4)]) for i in range(4)]; assert all(xs)
        if all((x>0)==(d>0) for x in xs): tot+=(1 if (d>0)==(e>0) else -1)
    return tot
if __name__=="__main__":
    Cf=json.load(open(sys.argv[1])); S=int(sys.argv[2]); C=[[round(S*x) for x in r] for r in Cf]; V=len(C); allv=list(range(V))
    us=[[3,-7,11,5],[-13,2,9,-4],[1,17,-6,8]]
    D=[deg(C,allv,u,V) for u in us]; assert len(set(D))==1; D=D[0]; s=1 if D>=0 else -1
    a=[]
    for j in range(V):
        lab=[x for x in allv if x not in (j,(j+1)%V)]; dd=[deg(C,lab,u,V) for u in us]; assert len(set(dd))==1; a.append(s*(D-dd[0]))
    c=[]
    for j in range(V):
        lab=[x for x in allv if x!=j]; dd=[deg(C,lab,u,V) for u in us]; assert len(set(dd))==1; c.append(s*(D-dd[0]))
    print("single-vertex costs",c)
    minors=min(abs(det([C[x] for x in G])) for G in itertools.combinations(range(V),4))
    print("integer map (entries scaled by",S,"):",C); print("all 4x4 minors nonzero:",minors>0,"| degree",s*D,"| neighbouring-pair costs",a,"| sum",sum(a),"| V(V-3)/2 =",V*(V-3)//2,"| b =",(V-3)//2)
