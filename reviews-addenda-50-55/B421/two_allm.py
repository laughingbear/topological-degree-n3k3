# period-2, 3 rows in the eigenspace E: exact certificate for ALL m (convexity)
from fractions import Fraction as F
from part2 import rref
fr=lambda s:F(s)
mu,nu=F(1,7),F(7)
V=[[fr(z) for z in r.split()] for r in ("-2.2683 -0.3244 -2.4176 2.4203 1.7237","-2.5152 -1.0464 -1.526 1.4133 2.8162","-1.7934 -0.0525 -1.6854 0.7136 2.873","-0.9598 -0.8169 -1.966 3.0 0.7566")]
import sys
def trial(mu,nu):
    d=[F(1)]*3+[mu,nu]; sh=lambda v,n:[x*q**n for x,q in zip(v,d)]
    e=lambda j:[F(int(i==j)) for i in range(5)]
    good=True
    for j in range(3):
        for k in range(2):
            i0=j-k; own=('c',k),('a',i0%2); T=[e(j),V[k],sh(V[2+i0%2],-(i0//2))]
            M,piv=rref(T); 
            if len(piv)<3: return False
            free=[c for c in range(5) if c not in piv]
            basis=[]
            for c in free:
                y=[F(0)]*5; y[c]=F(1)
                for i,q in enumerate(piv): y[q]=-M[i][c]
                basis.append(y)
            pt=[e(i) for i in range(3) if i!=j]
            for n in range(-4,5):
                for cl in range(2):
                    if (cl,n)!=(k,0): pt.append(sh(V[cl],n))
                    if 2*n+cl!=i0: pt.append(sh(V[2+cl],-n))
            I=[tuple(sum(a*b for a,b in zip(y,v)) for y in basis) for v in pt]
            cr=lambda u,v:u[0]*v[1]-u[1]*v[0]
            lo=[u for u in I if all(cr(u,v)>=0 for v in I)]; hi=[u for u in I if all(cr(u,v)<=0 for v in I)]
            if not lo or not hi: return False
            lo,hi=lo[0],hi[0]; n1=(-lo[1],lo[0]); n2=(hi[1],-hi[0]); s=lambda u:abs(u[0])+abs(u[1])
            z=[n1[i]/s(n1)+n2[i]/s(n2) for i in range(2)]
            y=[z[0]*a+z[1]*b for a,b in zip(*basis)]; val=lambda v:sum(a*b for a,b in zip(y,v))
            ok=y[3]>0 and y[4]>0 and all(val(p)>0 for p in pt) and all(val(t)==0 for t in T)
            for v in V: # convex in n, so growing at both ends => positive beyond
                ok&= val(sh(v,4))>val(sh(v,3)) and val(sh(v,-4))>val(sh(v,-3))
            good&=ok
    return good
print('W-coordinates positive',all(v[3]>0 and v[4]>0 for v in V),'mu=1/7,nu=7, all-m certificate:',trial(mu,nu))
