# Theorem A rule on Pak, and maximal circle-free size against the bound
from t2 import pak
from circ import *
import itertools,math
for m in (4,5,6,7,8):
    pos,mem=pak(m); tt,b,be,c,ga=pos
    M1=all((c[k]<c[l])<=(ga[k]>=ga[l]) for k in range(m) for l in range(m))
    M2=all(b[j]<c[k]*tt[i] and all(c[l]*tt[i]<=b[j] for l in range(k)) for i,j,k in mem)
    rule=[(x,y,z) for x in mem for y in mem for z in mem if x[0]==y[0] and y[2]>x[2] and z[1]==x[1] and z[0]<x[0] and z[2]<y[2]]
    print(m,len(mem),'M1',M1,'M2',M2,'forbidden paths',len(rule),'all circles',all(circle_nf(r,pos) for r in rule),'bound',round(math.sqrt(2*m*m*len({x[0] for x in mem}))+len({x[0] for x in mem}),1))
