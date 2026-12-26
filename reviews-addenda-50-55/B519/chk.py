# exact: Q on parabola t,k t^2 with tiny k: near in two fixed directions, not in the third
from fractions import Fraction as F
def near(e,Q,D,n,M=1):
    f=lambda p:e[0]*p[0]+e[1]*p[1]
    q=[f(p) for p in Q]; d=[f(p) for p in D]; sq=sorted(q); sd=sorted(d); c=0
    rq={}; rd={}
    for i,v in enumerate(sq): rq.setdefault(v,i)
    for i,v in enumerate(sd): rd.setdefault(v,i)
    for a in range(n):
        for b in range(n-a):
            i=rq[q[b]]; j=rd[d[a+b]]; s=F(a,n)*e[0]
            lo=sq[max(0,i-M)]+s; hi=sq[min(n-1,i+M)]+s
            c+= lo<=sd[min(n-1,j+M)] and hi>=sd[max(0,j-M)]
    return c
for n in (20,40,80):
    k=F(1,n**4)
    Q=[(F(b,n),k*F(b*b,n*n)) for b in range(n)]; D=[(F(x,n),F(0)) for x in range(n)]
    print(n,n*(n+1)//2,[near(e,Q,D,n) for e in((1,0),(1,1),(0,1),(k*-1,1))])
