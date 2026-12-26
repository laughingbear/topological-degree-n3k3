from fractions import Fraction as F
g=[2,3,4,9,11]; h=[F(1,12),F(2,3),F(1),F(17),F(9,2)]
Y={1:[0,3799,-4360,11,550],2:[266,19215,-27830,0,8349],3:[1111,73,-1850,666,0],
   4:[897050554,0,-1729567096,800496675,32019867]}
brow={1:0,2:3,3:4,4:1}
def sc(c):
    s=[x for x in c if x!=0]; return sum(1 for a,b in zip(s,s[1:]) if (a>0)!=(b>0))
ok=True
for j,y in Y.items():
    # values at b's: f_{j,k}(b_l)=y[brow l]*g^{-k}: sign of y[brow l]
    bv={l:y[brow[l]] for l in Y}
    print('j',j,'b-values sign',bv, 'need 0 at l=j and >0 else:', all((bv[l]==0)==(l==j) and bv[l]>=0 for l in Y))
    ok&=all((bv[l]==0)==(l==j) and bv[l]>=0 for l in Y)
    P=lambda n:sum(F(y[r])*F(g[r])**n for r in range(5))
    qc=[F(y[r])*h[r]*F(g[r])**(-j) for r in range(5)]   # Q(t)=sum qc_r (1/g_r)^t , t=s-j
    Q=lambda t:sum(qc[r]*F(g[r])**(-t) for r in range(5))
    # coefficient order by increasing base: P bases g increasing; Q bases 1/g -> reverse
    print('  P: sc',sc(y),'P(0)',P(0),'P(1)',P(1),'P(-1)',P(-1))
    print('  Q: sc',sc(qc[::-1]),'Q(0)',Q(0),'Q(1)',float(Q(1)),'Q(-1)',float(Q(-1)))
    ok&= sc(y)==2 and P(0)==0 and P(1)>0 and P(-1)>0 and Q(0)==0 and Q(1)>0 and Q(-1)>0
    # brute integer check too
    ok&= all(P(n)>0 for n in range(-40,41) if n) and all(Q(t)>0 for t in range(-40,41) if t)
    # rank of {G^{-j}h, c, e_r}
    rr=brow[j]; M=[[h[r]*F(g[r])**(-j) for r in range(5)],[F(1)]*5,[F(int(r==rr)) for r in range(5)]]
    # rank: nonzero 3x3 minor
    import itertools
    def det3(A): return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))
    rk3=any(det3([[M[i][c] for c in cols] for i in range(3)])!=0 for cols in itertools.combinations(range(5),3))
    print('  rank3',rk3); ok&=rk3
# distinctness: a_i ~ c_l as rays iff h_r g_r^{-(i+l)} const in r; check h_r*g_r^{-s} never constant for any integer s
rat=lambda s:[h[r]*F(g[r])**(-s) for r in range(5)]
print('a ~ c possible for s in [-200,200]?', any(len(set(rat(s)))==1 for s in range(-200,201)))
print('h_0/h_1 =',h[0]/h[1],'(2/3)^s=1/8 impossible: (3/2)^s=8 no integer s')
print('ALL OK' if ok else 'FAIL')
