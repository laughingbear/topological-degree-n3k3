import random,time
from circ import *
random.seed(5)
def rv():
    return F(random.randint(1,30)) if random.random()<.5 else F(2)**random.randint(-6,8)*random.randint(1,5)
t0=time.time(); cnt=dict(J=0,Jbad=0,K=0,Kbad=0,near=0,nearcirc=0,S=0,Sbad=0,Jfree=0)
while time.time()-t0<90:
    t3,t=sorted((rv(),rv()))
    if t3==t: continue
    b=[rv() for _ in range(3)]; c=[rv() for _ in range(3)]
    # beta,gamma may be negative as long as all sums are > 0
    be=[F(random.randint(-10,30),random.choice((1,3,10))) for _ in range(3)]; ga=[F(random.randint(-10,30),random.choice((1,3,10))) for _ in range(3)]
    if min(be)+min(ga)<=0 or len(set(be))<3 or len(set(ga))<3 or len(set(c))<3 or len(set(b))<3: continue
    pos=([t3,t],b,be,c,ga)
    # k=0,k2=1,k3=2 ; j=0,j2=1,j3=2 ; t index 1, t3 index 0
    s=be[0]-be[1]; D2=be[0]+ga[1]; D3=be[0]+ga[2]
    H1= b[0]<c[0]*t and b[1]<c[1]*t and c[0]<c[1] and b[0]<b[1]
    H2= ga[0]>=ga[1]
    H3= s<=0 or D3*(b[1]-b[0])>=s*(c[2]*t-b[0])
    H4= all(D3*(c[1]*u-b[0])>=D2*(c[2]*u-b[0]) for u in (t3,t))
    M=[(0,0,2),(1,1,1),(1,0,0)]
    if H1 and H2 and H3 and H4:
        cnt['J']+=1; cnt['Jbad']+= not circle_nf(M,pos)
        cnt['Jfree']+= not any(crossing_nf(M[x],M[y],pos) for x,y in((0,1),(0,2),(1,2)))
    # Lemma K: T3=(t3,j3,k), share k
    if H1 and H2 and b[1]>=c[0]*t and b[0]<=c[1]*t3:
        cnt['K']+=1; cnt['Kbad']+= not circle_nf([(0,2,0),(1,1,1),(1,0,0)],pos)
    elif H1 and H2 and random.random()<.05:
        cnt['near']+=1; cnt['nearcirc']+=circle_nf(M,pos)
print(cnt)
