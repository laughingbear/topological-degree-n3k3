import sys, random; sys.path.insert(0,'/home/claude/review80/rev')
from evalsys import evaluate; from rq import Deg, det4, sg, cross3
ok=bad=0; X=(3,-7,11,5)
for s in range(400):
    rng=random.Random(s); n=rng.randint(5,14); R=10**6
    H=[tuple(rng.randint(-R,R) for _ in range(4)) for _ in range(n)]; Q=[tuple(rng.randint(-R,R) for _ in range(4)) for _ in range(n)]
    V=lambda i:H[i%n]
    for k in range(n):
        try:
            Nk=cross3(V(k),Q[k],V(k+1)); Nm=cross3(V(k-1),Q[(k-1)%n],V(k)); g=cross3(Nk,Nm,V(k))
            t1=sg(det4(V(k),V(k+1),g,X))*sg(det4(V(k),V(k+1),Q[k],X)); t2=sg(det4(V(k-1),V(k),g,X))*sg(det4(V(k-1),V(k),Q[(k-1)%n],X))
            a=sg(det4(V(k),Q[k],V(k+1),V(k-1))); b=sg(det4(V(k-1),Q[(k-1)%n],V(k),V(k+1)))
            if 0 in (t1,t2,a,b): continue
            if (t1==t2)==(a==b): ok+=1
            else: bad+=1
        except Deg: pass
print('criterion agree',ok,'disagree',bad)
