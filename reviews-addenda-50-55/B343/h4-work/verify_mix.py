# second, separately written check of the mixes: integer coordinates, own orientation code,
# cyclic totals from exact 5x5 determinants on the moment curve (small V) 
import json, sys
from fractions import Fraction
from itertools import combinations
from math import lcm
import planar  # only to rebuild the same point sets
def det(M):
    M=[list(map(Fraction,r)) for r in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
def vec_int(pts):
    L=1
    for x,y in pts: L=lcm(L,Fraction(x).denominator,Fraction(y).denominator)
    P=[(int(x*L),int(y*L)) for x,y in pts]; N=len(P)
    E={}
    for i in range(N):
        for j in range(i+1,N):
            ax,ay=P[i];bx,by=P[j]
            pos=sum(1 for k in range(N) if k!=i and k!=j and (bx-ax)*(P[k][1]-ay)-(by-ay)*(P[k][0]-ax)>0)
            m=min(pos,N-2-pos); E[m]=E.get(m,0)+1
    return E
def cyc_totals_det(V):
    pts=[(1,t,t*t,t**3,t**4) for t in range(1,V+1)]
    E={}
    for T in combinations(range(V),4):
        pos=0
        for x in range(V):
            if x in T: continue
            if det([pts[i] for i in T]+[pts[x]])>0: pos+=1
        m=min(pos,V-4-pos); E[m]=E.get(m,0)+6
    return E
V=int(sys.argv[1]); d=json.load(open(f"mix_V{V}.json"))
tot={}
cls=0; h4=0
for h,s,x in d["solution"]:
    pts=planar.chained(h,s); e=vec_int(pts)
    assert len(pts)==V-2
    hull=e[0]; h4+= x*(hull==4); cls+=x
    for k,v in e.items(): tot[k]=tot.get(k,0)+x*v*V   # each class has V edges
ref=cyc_totals_det(V) if V<=25 else None
print("V",V,"classes",cls,"hull-4 edges",h4,"totals",dict(sorted(tot.items())))
if ref: print(" cyclic by determinants",dict(sorted(ref.items())),"EQUAL" if ref==tot else "DIFFERENT")
