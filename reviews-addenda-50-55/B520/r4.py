# R4 exact: every inequality of the proof, with |A|,|B|<=n unequal; Fractions
import random,time
from fractions import Fraction as F
rng=random.Random(11);t=time.time();N=0;f=[0]*8;mp=None;emptybad=0
while time.time()-t<50:
    n=rng.randint(6,60);na=rng.randint(max(2,n//2),n);nb=rng.randint(max(2,n//2),n)
    mode=rng.randint(0,3)
    if mode==0: pr=rng.random();adj=[{j for j in range(nb) if rng.random()<pr} for i in range(na)]
    elif mode==1:
        kk=rng.randint(2,5);ca=[rng.randrange(kk) for _ in range(na)];cb=[rng.randrange(kk) for _ in range(nb)]
        e=rng.choice([0,.02,.1]);adj=[{j for j in range(nb) if (ca[i]==cb[j])!=(rng.random()<e)} for i in range(na)]
    elif mode==2: adj=[{j for j in range(nb) if (i*na+j*3)%n<rng.randint(1,n)} for i in range(na)]
    else:
        th=rng.random();adj=[{j for j in range(nb) if i/na+j/nb<th*2} for i in range(na)]
    S=sum(map(len,adj))
    if S==0: continue
    c=F(S,n*n)*rng.choice([1,F(1,2)]);d=c**3/256
    A0=[i for i in range(na) if len(adj[i])>=c*n/2]
    com=[[len(adj[i]&adj[j]) for j in range(na)] for i in range(na)]
    best=None
    for b in range(nb):
        U=[i for i in A0 if b in adj[i]]
        bad=sum(com[i][j]<d*n for i in U for j in U)
        v=len(U)**2-c*c/(8*d)*bad
        if best is None or v>best[0]: best=(v,U,bad)
    v,U,bad=best;N+=1;emptybad+=bad>0
    f[0]+=v<c*c*n*n/8
    f[1]+=len(U)<c*n/3
    f[2]+=bad>8*d/(c*c)*len(U)**2
    A1=[i for i in U if sum(com[i][j]<d*n for j in U)<=c/16*len(U)]
    f[3]+=2*len(A1)<len(U)
    B1=[b for b in range(nb) if sum(b in adj[i] for i in A1)>=c/4*len(A1)]
    f[4]+=len(B1)<c*n/4
    f[5]+=sum(len(adj[i]&set(B1)) for i in A1)<c*c/24*n*n
    cp=c**5/12288
    for a in A1[:8]:
        for b in B1[:8]:
            P=sum(com[a][x] for x in A1 if b in adj[x])
            f[6]+=P<cp*n*n
print('graphs',N,'with bad pairs in best U',emptybad,'fails',f)
