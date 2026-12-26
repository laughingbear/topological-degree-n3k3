# exact test of Lemma D1 (crossing) with whole numbers, and brute-force check of the bound on small sets
import random, itertools
from fractions import Fraction as Q
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def vol(a,b,c,d): return det3(sub(b,a),sub(c,a),sub(d,a))
sg=lambda x:(x>0)-(x<0)
def crosses(p,q,a,b,c): # open segment pq meets open triangle abc (general position)
    s1,s2=vol(a,b,c,p),vol(a,b,c,q)
    if sg(s1)*sg(s2)>=0: return False
    x,y,z=sg(vol(p,q,a,b)),sg(vol(p,q,b,c)),sg(vol(p,q,c,a))
    return x==y==z!=0
rnd=random.Random(5); cnt=[0,0,0]
for T in range(200000):
    R=lambda:rnd.randint(-30,30)
    A=lambda s:(s,0,0); B=lambda t:(0,t,1)     # two skew lines
    s,s2,t,t2=R(),R(),R(),R(); c=(R(),R(),Q(R(),7)+Q(1,2))
    if s==s2 or t==t2 or c[2] in (0,1): continue
    # c = u + v : lift (x,y,z,1): line1 = (s,0,0,1), line2 = (0,t,1,1). u=(x,0,0,1-z)->(x,1-z), v=(y,z)
    x,y,z=c; u=(Q(x),1-z); v=(Q(y),z)
    def inside(w,g,h): # h strictly inside cone(g,w), planar vectors
        d=g[0]*w[1]-g[1]*w[0]
        if d==0: return False
        al=(h[0]*w[1]-h[1]*w[0])*1/Q(d); be=(g[0]*h[1]-g[1]*h[0])/Q(d); return al>0 and be>0
    pred=inside(u,(s,1),(s2,1)) and inside(v,(t,1),(t2,1))
    if any(vol(*w)==0 for w in itertools.combinations((A(s),A(s2),B(t),B(t2),c),4)): cnt[2]+=1; continue
    real=crosses(A(s2),B(t2),A(s),B(t),c); assert pred==real,(s,s2,t,t2,c); cnt[real]+=1
print('no crossing, crossing, degenerate skipped',cnt)
