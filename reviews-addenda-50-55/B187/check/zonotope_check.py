# Review B187: remark Z. Exact counterexample to "Theorem A holds word for word for full lines".
# W: h = 0 (P-line, jump tw). P'-lines h = s - 2i (jump 1), P-lines h = -(s - (2i+1)) (jump 1), i = 0..N-1. All P x P' crossings have one sign.
# Hub polygon: slope changes at half-integers, crossing the image of W twice round each integer.
from fractions import Fraction as F
import math
N=30; tw=F(1,1000)
lines=[('Pp',F(1),F(-2*i),F(1)) for i in range(N)]+[('P',F(-1),F(2*i+1),F(1)) for i in range(N)]+[('P',F(0),F(0),tw)]
m=2*N; const=F(3,2)-N-tw      # translation in the height direction: heights above W alternate between 1/2 and 3/2
hK=lambda s,h: sum(t*max(F(0),h-w*s-c) for _,w,c,t in lines)+const*h
k2=lambda s,h: sum(t for _,w,c,t in lines if h-w*s-c>0)+const
d=F(1,10**6)
hs=[k2(F(2*j+1,2),d) for j in range(-1,m)]
print('heights along W (cell above W):',sorted(set(map(str,hs))),' cell below W smallest',min(k2(F(2*j+1,2),-d) for j in range(-1,m)))
sl=[(hK(F(j)+F(3,4),F(0))-hK(F(j)+F(1,4),F(0)))*2 for j in range(-1,m)]     # slope of image of W on (j,j+1)
bends=[b-a for a,b in zip(sl,sl[1:])]; print('bends at the integers:',set(map(str,bends)))
C=F(1,8); 
# hub j (j = 0..m-1): line through (j, g(j)+C) with the mean slope: used on (j-1/2, j+1/2)
hub=[(( sl[j]+sl[j+1])/2, hK(F(j),F(0))+C) for j in range(m)]
H=lambda s:max(a*(s-j)+b for j,(a,b) in enumerate(hub))
dips=sh=0; prod=F(1)
for j in range(m):
    a,b=hub[j]
    assert H(F(j))==b
    ea=C/(a-sl[j]); eb=C/(sl[j+1]-a)          # ends j-ea, j+eb
    assert H(j-ea)==hK(j-ea,F(0)) and H(j+eb)==hK(j+eb,F(0)) and hK(F(j),F(0))<H(F(j)) and ea<F(1,2) and eb<F(1,2)
    ka,kb=k2(j-ea,d),k2(j+eb,d); Qa=a-sl[j]; Qb=sl[j+1]-a; rho=(Qa+Qb)/(ka+kb); M=F(1); dips+=1; sh+= M<=3*rho
R=max(hs)/min(hs); print('complete dips of W',dips,'shallow (M <= 3 rho)',sh,'| height ratio along W',R,'| Theorem A allows at most log2 R =',math.log2(R))
