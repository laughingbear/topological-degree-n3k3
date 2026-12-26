# (a) pair facts used in Lemma S / x>0 ; (b) depth statement H3 with c3 t<=b2, c3<c2 ; (c) deep free triples of path type: how often circle
import random,time
from circ import *
random.seed(11); t0=time.time(); n=0; tot=0; circ=0; H3viol=0; imp=0
while time.time()-t0<80:
    rho=random.choice((4,50,1000)); ex=lambda a,b:F(rho)**random.randint(a,b)*random.randint(1,3)
    t3,t=ex(-6,-1),ex(0,1)
    if t3>=t: continue
    c=sorted({ex(0,6) for _ in range(3)}); 
    if len(c)<3: continue
    c1,c3,c2=c
    b1=ex(-8,3); b2=ex(-8,6)
    if not(b1<c1*t and b2<c2*t and b1<c3*t3 and b1<b2 and b2<c3*t): continue   # deep: b2 < c3 t
    be=[F(random.randint(1,40),random.choice((1,7,50))) for _ in range(2)]; ga=sorted((F(random.randint(1,40),random.choice((1,7,50))) for _ in range(3)),reverse=True)
    if len(set(ga))<3 or be[0]==be[1]: continue
    pos=([t3,t],[b1,b2],be,[c1,c2,c3],[ga[0],ga[2],ga[1]])
    M=[(0,0,2),(1,1,1),(1,0,0)]
    if any(crossing_nf(M[x],M[y],pos) for x,y in((0,1),(0,2),(1,2))): continue
    s=be[0]-be[1]; D3=be[0]+ga[1]; D2=be[0]+ga[2]
    h3=D3*(b2-b1)>=s*(c3*t-b1)
    q=circle_nf(M,pos); tot+=1; circ+=q
    if h3: imp+=1; H3viol+= not q
print('deep pairwise-free paths',tot,'circles',circ,'with H3',imp,'H3 but no circle',H3viol)
