import json,itertools as it,sys
from math import comb
from fractions import Fraction as F
from collections import Counter
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def planar(k,ch,D=10**6):
    # own construction: hull = k rational points on the unit circle; c_i points on a very flat arc bent inward along edge i
    import math
    pts=[]
    for i in range(k):
        t=F(round(1000*math.tan(math.pi*(i+.37)/k-math.pi/2+1e-9)),1000)
        d=1+t*t; pts.append(((1-t*t)/d,2*t/d))
    pts=pts if orient(*pts[:3])>0 else pts[::-1]
    out=list(pts)
    for i in range(k):
        p,q=pts[i],pts[(i+1)%k]; e=(q[0]-p[0],q[1]-p[1]); n=(-e[1],e[0])
        for m in range(1,ch[i]+1):
            t=F(m,ch[i]+1)+F(m*m,(ch[i]+1)**2*97*(i+3)); 
            assert 0<t<1
            d=t*(1-t)/D; out.append((p[0]+t*e[0]+d*n[0],p[1]+t*e[1]+d*n[1]))
    return out
def Ej(X):
    n=len(X);E=[0]*((n-2)//2+1)
    for a,b in it.combinations(X,2):
        l=r=0
        for c in X:
            if c is a or c is b: continue
            o=orient(a,b,c); assert o!=0,"three on a line"
            if o>0:l+=1
            else:r+=1
        E[min(l,r)]+=1
    return E
def cyc(V):
    N=[0]*((V-4)//2+1)
    for S in it.combinations(range(V),4):
        # sign of prod (t - t_i) alternates between the points
        s=sum(1 for t in range(V) if t not in S and sum(x>t for x in S)%2)
        N[min(s,V-4-s)]+=1
    return [6*x for x in N]
def hull(P):
    P=sorted(P)
    def h(Q):
        r=[]
        for p in Q:
            while len(r)>1 and orient(r[-2],r[-1],p)<=0:r.pop()
            r.append(p)
        return r
    return len(h(P))+len(h(P[::-1]))-2
if __name__=="__main__":
  for V in (15,21,25,31):
    sol=json.load(open(f'../h4-work/mix_V{V}.json'))['solution']
    tot=None;m=0;h=[];S5=Counter()
    for k,ch,mult in sol:
        X=planar(k,ch); assert len(X)==V-2 and hull(X)==k
        e=Ej(X); assert e[0]==k; h.append(k); m+=mult
        tot=[mult*x+(tot[i] if tot else 0) for i,x in enumerate(e)]
        if V<=25:
            for q in it.combinations(X,5): S5[hull(q)]+=mult
    c=cyc(V); assert all(x%V==0 for x in c)
    print(V,'classes',m,(V-1)//2,'hulls',h,'EQUAL' if [x*V for x in tot]==c else 'DIFF',tot,[x//V for x in c])
    if V<=25: print('   5-subsets /C(V,7):',[float(F(S5[i]*V,comb(V,7))) for i in(3,4,5)],[str(F(S5[i]*V,comb(V,7))) for i in(3,4,5)])
    if V==15:
        S6=Counter()
        for k,ch,mult in sol:
            for q in it.combinations(planar(k,ch),6): S6[hull(q)]+=mult
        print('   6-subsets /C(V,8):',[float(F(S6[i]*V,comb(V,8))) for i in(3,4,5,6)])
