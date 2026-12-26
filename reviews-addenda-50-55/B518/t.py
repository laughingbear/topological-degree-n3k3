# T7 exact: line a_i+b_j=d_x relation vector never 0; and flat-arc example near in 2 fixed directions
from fractions import Fraction as F
bad=sum(1 for i in range(1,30) for j in range(1,30) if (2*(-i-j)+2*i,2*(-i-j)+2*j,2)==(0,0,0)); print("T7 exact zeros",bad)
import random
random.seed(1)
def run(n,k,std):
    # Q=(t,k t^2), D=(x,0) on a wide range, A=(P,0); directions integer (e1,e2)
    Q=[(F(j,n),(k if not std else 1)*F(j,n)**2) for j in range(n)]
    D=[(F(3*x,n)-F(1,2),F(0)) for x in range(n)]
    dirs=[(1,0),(1,2)] if not std else [(1,0),(0,1)]
    rk=[]
    for e in dirs:
        q=[e[0]*u[0]+e[1]*u[1] for u in Q]; d=[e[0]*u[0]+e[1]*u[1] for u in D]
        rk.append((e,q,sorted(q),d,sorted(d)))
    M=2; seen=set(); cnt=0
    for a in range(n):
        s=F(random.randint(500,1500),1000); P=F(random.randint(0,1000),1000); usedx=set()
        for b in range(n):
            y=P+s*Q[b][0]; x=round((y+F(1,2))*n/3)
            if not 0<=x<n or x in usedx or (b,x) in seen: continue
            ok=True
            for e,q,qs,d,ds in rk:
                i=qs.index(q[b]); lo,hi=qs[max(0,i-M)],qs[min(n-1,i+M)]
                if len(set(ds))==1: dl=dh=ds[0]
                else:
                    r=ds.index(d[x]); dl,dh=ds[max(0,r-M)],ds[min(n-1,r+M)]
                p=e[0]*P
                if p+s*hi<dl or p+s*lo>dh: ok=False
            if ok: usedx.add(x); seen.add((b,x)); cnt+=1
    return cnt/n**2
for n in (30,60,120): print(n,"two fixed dirs, k=2^-n:",run(n,F(1,2**n),0)," standard position:",run(n,F(1,2**n),1))
