# check Lemma Cor: number of corners of a group is <= (2M+1)*ceil(2pi/delta)
import math,random
def corners(P,M,delta):
    h=1.5*delta; c=0
    for i,u in enumerate(P):
        angs=sorted(math.atan2(w[1]-u[1],w[0]-u[0]) for j,w in enumerate(P) if j!=i)
        N=len(angs); best=0
        A=angs+[a+2*math.pi for a in angs]
        r=0
        for l in range(N):
            while r<l+N and A[r]-A[l]<=2*h: r+=1
            best=max(best,r-l)
        if N-best<=M: c+=1
    return c
random.seed(1)
for name,gen in [('disc',lambda:(random.random(),random.random())),
                 ('segment',lambda:(random.random(),1e-3*random.random())),
                 ('arc',lambda:(lambda t:(math.cos(t),math.sin(t)))(random.random()*0.5))]:
    for M in (0,2,5):
        P=[gen() for _ in range(300)]
        d=0.3
        print(name,M,corners(P,M,d),'bound',(2*M+1)*math.ceil(2*math.pi/d))
