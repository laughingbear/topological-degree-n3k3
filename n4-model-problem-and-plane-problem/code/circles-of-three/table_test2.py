import random,sys,collections,time,functools
from table_test import table
from ex import *
# Pak / P822 points m: hub index i=j-k
def pak(m,M=1):
    q=4*(M+m);d=dict(logb=[F(q**(2*j-1),M+j) for j in range(1,m+1)],logbeta=[F(1,M+j) for j in range(1,m+1)],logc=[F(q**(2*k),M+k) for k in range(1,m+1)],loggam=[F(1,M+k) for k in range(1,m+1)],logt=[F(q)**(2*i) for i in range(-m+1,m)])
    C=Conf(d);mem=[(j-k+m-1,j,k) for j in range(m) for k in range(m)]
    B,bad=order(C,mem);return C,mem,len(bad)
C,mem,bad=pak(6);print('Pak m=6 crossings',bad,dict(table(C,mem,60)),flush=True)
tot=collections.Counter();t0=time.time();R=random.Random(int(sys.argv[1]));fam=0;sizes=[]
while time.time()-t0<float(sys.argv[2]):
    n=5;H=R.choice([6,8,12]);s=R.choice([1,2,3])
    f=lambda:F(math.exp(s*R.gauss(0,1))).limit_denominator(10**4)+F(1,10**4)
    d=dict(logb=[f() for _ in range(n)],logbeta=[f() for _ in range(n)],logc=[f() for _ in range(n)],loggam=[f() for _ in range(n)],logt=sorted({f() for _ in range(H)}))
    if len(set(d['logbeta']))<n or len(set(d['loggam']))<n: continue
    C=Conf(d);H=len(d['logt'])
    cand=[(h,j,k) for h in range(H) for j in range(n) for k in range(n)];R.shuffle(cand)
    F_=[]
    for m in cand:
        if any((m[0]==x[0])+(m[1]==x[1])+(m[2]==x[2])>=2 for x in F_): continue
        if all((before(C,m,x) if m[0]<x[0] else before(C,x,m) if x[0]<m[0] else (before(C,m,x) or before(C,x,m))) for x in F_): F_.append(m)
    fam+=1;sizes.append(len(F_));tot+=table(C,F_,40)
print('families',fam,'mean size',sum(sizes)/fam,'max',max(sizes),dict(tot))
