import random,math
from itertools import product
random.seed(1)
cr=lambda u,v:u[0]*v[1]-u[1]*v[0]
bad=0;cl=0;mx=0
for rep in range(300):
    n=random.randint(4,30);R=random.randint(2,6)
    G=[(random.randint(-10**6,10**6),random.randint(-10**6,10**6),s) for s in'pq' for _ in range(n)]
    key=lambda v:math.atan2(v[1],v[0])%math.pi
    G.sort(key=key);sz=-(-2*n//R);bl=[G[i:i+sz] for i in range(0,2*n,sz)]
    N=len(bl)
    if N<2:continue
    assert max(map(len,bl))<=2*n/R+1
    mark=[]
    for i in range(N):
        u=bl[i-1][-1];w=bl[i][0];a=key(u);b=key(w)
        if b<a:b+=math.pi
        th=(a+b)/2;mark.append((math.cos(th),math.sin(th)))
    classes=set()
    for i in range(N):
        e=mark[i];f=mark[(i+1)%N]
        for x in bl[i]:
            if x[2]!='p':continue
            for l in range(N):
                if l==i:continue
                for y in bl[l]:
                    if y[2]!='q':continue
                    E=lambda v:cr(e,v);H=lambda v:cr(f,v)
                    sg=1 if E(bl[i][0])*H(bl[i][0])>0 else -1
                    p=(E(x),sg*H(x));q=(E(y),sg*H(y))
                    s=1 if p[0]>0 else -1
                    p=(s*p[0],s*p[1]);q=(s*q[0],s*q[1])
                    if not(p[0]>0 and p[1]>0 and q[0]*q[1]<0):bad+=1
                    classes.add((i,s,q[0]>0));cl+=1
    mx=max(mx,len(classes)/(4*R))
print('Theorem R split: pairs',cl,'bad',bad,'max classes/(4R)',mx)
