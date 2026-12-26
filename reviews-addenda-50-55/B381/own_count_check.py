# numeric sanity check of the counting step in the proof of Theorem (A'): for given m,h, every triple a<b<c with
# b-a>h, c-b>h gets (u,v,p,q); check the stated inequalities, the number of p and of q, and the final sums.
import math, itertools, collections
from fractions import Fraction as F
for m,h in [(40,1),(60,2),(97,3),(150,5),(200,1),(128,4),(129,4)]:
    ps=collections.defaultdict(set); qs=collections.defaultdict(set); cnt=collections.Counter()
    for a in range(1,m+1):
        for b in range(a+h+1,m+1):
            u=0
            while not (2**u*h < b-a <= 2**(u+1)*h): u+=1
            G=2**u*h; p=-(-a//G)*G
            for c in range(b+h+1,m+1):
                v=0
                while not (2**v*h < c-b <= 2**(v+1)*h): v+=1
                H=2**v*h; q=-(-b//H)*H
                assert G<m and H<m
                assert 1<=a<=p<b<=q<c<=m and a>p-G and b<=p+2*G and b>q-H and c<=q+2*H
                ps[(u,v)].add(p); qs[(u,v,p)].add(q); cnt[(u,v)]+=1
    for (u,v),P in ps.items():
        G=2**u*h; H=2**v*h
        assert len(P)<=F(m,G)
        for p in P: assert len(qs[(u,v,p)])<=F(2*G,H)+2
        per=F(m,G)*(F(2*G,H)+2)*(G+min(H,2*G)+2*H)
        assert per<=16*m*F(max(G,H),min(G,H))
    U=0
    while 2**U*h<m: U+=1
    S=sum(2**abs(u-v) for u in range(U) for v in range(U))
    assert S==4*2**U-3*U-4 and S<F(8*m,h)
    print('m=%d h=%d: inequalities for all %d fat triples hold; classes %d; sum 2^|u-v| = %d < 8m/h = %.1f'%(m,h,sum(cnt.values()),len(ps),S,8*m/h))
for m in [1,2,5,64,65,100,10**4,10**6,123457]:
    h=math.isqrt(64*m); h+= (h*h<64*m)   # ceil(8 sqrt m), exact
    assert (h-1)**2<64*m<=h*h
    # 2mh + 128 m^2/h <= 32 m^1.5 + 2m  <=>  compare exactly: 2mh-2m-16 m^1.5 <= 0 and 128m^2/h <= 16 m^1.5
    assert (h-1)**2 < 64*m and 64*m <= h*h      # h-1 < 8 sqrt m <= h
    print('m=%d h=%d: 2m(h-1) < 16 m^1.5 and 128 m^2/h <= 16 m^1.5 hold'%(m,h))
