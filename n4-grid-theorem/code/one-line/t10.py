# greedy families: (i) crossing-free vs 2|B|+(a+1)|A| ; (ii) circle-free, M1 positions, depth count vs sqrt(2|A||B||C|)+D|A|
import random,time,itertools,math
from circ import *
from t8f import rv,m
random.seed(8); t0=time.time(); best=0; n1=0; bad1=0; tight=0
while time.time()-t0<35:
    n=random.choice((4,5,6)); 
    lac=random.random()<.5
    val=(lambda:F(random.randint(100,130))) if not lac else (lambda:F(3)**random.randint(0,6)*random.randint(1,4))
    pos=tuple(sorted({val() for _ in range(n)}) if i==0 else [val() for _ in range(n)] for i in range(5)); tt,b,be,c,ga=pos
    if len(set(be))<n or len(set(b))<n or len(set(c))<n or len(set(ga))<n: continue
    nA=len(tt)
    I=[m(pos,j,k,u) for j in range(n) for k in range(n) for u in(tt[0],tt[-1])]; lo,hi=min(I),max(I)
    un=[[lo<=(b[j]-b[l])/(be[j]-be[l])<=hi for l in range(n) if l!=j] for j in range(n)]
    a=max(map(sum,un))
    mem=[(i,j,k) for i in range(nA) for j in range(n) for k in range(n)]; random.shuffle(mem); fam=[]
    for T in mem:
        if all(sum(x==y for x,y in zip(T,S))<2 and not crossing_nf(T,S,pos) for S in fam): fam.append(T)
    n1+=1; bad1+=len(fam)>2*n+(a+1)*nA; tight=max(tight,len(fam)/(2*n+(a+1)*nA))
print('unclear theorem: families',n1,'violations',bad1,'largest share of bound',round(tight,2))
n2=0;bad2=0;t2=0;t0=time.time();big=0
while time.time()-t0<45:
    n=random.choice((4,5)); rho=random.choice((3,30)); sh=random.choice((0,1,2))
    c=[F(rho)**k*random.randint(1,2) for k in range(n)]; 
    if len(set(c))<n: continue
    c.sort(); ga=sorted({F(random.randint(1,60)) for _ in range(n)},reverse=True)
    if len(ga)<n: continue
    tt=[F(rho)**(i-n) for i in range(2*n)]; b=[F(rho)**(j-sh)*F(random.randint(1,9),10) for j in range(n)]; be=[F(1,random.randint(1,40)) for _ in range(n)]
    pos=(tt,b,be,c,ga)
    dep=lambda T:sum(1 for k in range(T[2]+1) if c[k]*tt[T[0]]>b[T[1]])
    mem=[(i,j,k) for i in range(2*n) for j in range(n) for k in range(n) if b[j]<c[k]*tt[i]]; random.shuffle(mem); fam=[]
    mem.sort(key=lambda T:(abs((T[0]-n)-(T[1]-T[2])),random.random()))
    for T in mem:
        if all(sum(x==y for x,y in zip(T,S))<2 and not crossing_nf(T,S,pos) for S in fam) and not any(circle_nf([S,U,T],pos) for S,U in itertools.combinations(fam,2)): fam.append(T)
    n2+=1
    for D in range(1,n+1):
        f=[T for T in fam if dep(T)<=D]; A=len({T[0] for T in f}) or 1; B=len({T[1] for T in f}); C=len({T[2] for T in f})
        bd=math.sqrt(2*A*B*C)+D*A; bad2+=len(f)>bd; t2=max(t2,len(f)/bd)
    big=max(big,len(fam)/n**2)
print('depth theorem: families',n2,'violations',bad2,'largest share of bound',round(t2,2),'largest size/n^2',big)
