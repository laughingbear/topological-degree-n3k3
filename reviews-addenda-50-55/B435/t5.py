# Claim C on abstract stacked holes: hill climb on 3(plus-minus)-(2V-7), V-4 tetrahedra
import random
from collections import Counter
random.seed(5);c=Counter()
def det(m):
    m=[r[:] for r in m];n=4;p=1;s=1
    for k in range(3):
        if m[k][k]==0:
            for i in range(k+1,4):
                if m[i][k]:m[i],m[k]=m[k],m[i];s=-s;break
            else:return 0
        for i in range(k+1,4):
            for j in range(k+1,4):m[i][j]=(m[i][j]*m[k][k]-m[i][k]*m[k][j])//p
        p=m[k][k]
    return s*m[3][3]
def cov(M,q):
    d=det(M)
    if d==0:return None
    s=1 if d>0 else -1
    r=[det([q if j==i else M[j] for j in range(4)])*s for i in range(4)]
    if 0 in r:return None
    return s if min(r)>0 else 0
for it in range(400):
    n=random.randint(3,9);T=[(0,1,2,3)];free=[(0,i) for i in range(4)];x=4
    while len(T)<n:   # oriented: replace corner i by new corner, swap to keep orientation coherent
        a,i=free.pop(random.randrange(len(free)) if random.random()<.5 else 0);t=list(T[a]);t[i]=x;x+=1
        j=(i+1)%4;t[i],t[j]=t[j],t[i];T.append(tuple(t));free+=[(len(T)-1,q) for q in range(4) if q!=j]
    V=n+4;cv=[1000,1000,1000,1000]
    C=[[random.randint(-1000,1000) for _ in range(4)] for _ in range(x)]
    if random.random()<.7:
        for i in range(4):C[i]=[(1000 if i==j else 0)+random.randint(-9,9) for j in range(4)]
        if random.random()<.5:C[0],C[1]=C[1],C[0]
    def ev(C):
        P=[cov([C[i] for i in t],cv) for t in T];M=[cov([C[i] for i in t],[-y for y in cv]) for t in T]
        if None in P or None in M:return None
        return M.count(1)-M.count(-1),M.count(-1),P.count(1),P.count(-1)
    b=ev(C)
    for st in range(700):
        D=[r[:] for r in C];i=random.randrange(x);D[i]=[random.randint(-1000,1000) for _ in range(4)] if random.random()<.6 else [y+random.randint(-150,150) for y in D[i]]
        e=ev(D)
        if e is None:continue
        d,m,p,q=e;c['tests']+=1
        if 3*d>2*V-7+p-2*m:c['BAD']+=1
        if 3*d==2*V-7+p-2*m:c['tight, x=%d'%p]+=1
        if 3*d>2*V-7+q:c['other sign convention fails']+=1
        if b is None or d>=b[0]:C,b=D,e
print(c)
