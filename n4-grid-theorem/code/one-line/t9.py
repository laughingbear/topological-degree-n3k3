import random,time,itertools,math
from circ import *
from t8f import rv,m
random.seed(33); t0=time.time()
R={k:[0,0,0] for k in('J','K','Jm','Km')}
while time.time()-t0<60:
    lo,hi=sorted((rv(),rv()))
    b=[rv() for _ in range(3)]; c=[rv() for _ in range(3)]; be=[rv() for _ in range(3)]; ga=[rv() for _ in range(3)]
    if lo==hi or any(len(set(z))<3 for z in(b,c,be,ga)): continue
    pos=([lo,hi],b,be,c,ga); mm=lambda j,k,u:m(pos,j,k,[lo,hi][u])
    def chk(n,M):
        q=circle_nf(M,pos); R[n][0]+=1; R[n][1]+=not q
        if R[n][0]%5==0: R[n][2]+= not any(crossing_nf(x,y,pos) for x,y in itertools.combinations(M,2))
    # T1=(t,0,0) T2=(t,1,1); T3 uses j=2 or k=2
    if mm(1,1,1)<mm(0,0,1):   # T2 before T1, hub t=hi, T3 at lo (earlier)
        if be[0]>be[1] and all(mm(0,1,u)<=mm(0,2,u) for u in(0,1)) and mm(0,2,1)<=mm(1,2,1): chk('J',[(0,0,2),(1,1,1),(1,0,0)])
        if ga[0]>ga[1] and mm(0,0,1)<=mm(1,0,1) and all(mm(0,1,u)<=mm(0,0,u) for u in(0,1)): chk('K',[(0,2,0),(1,1,1),(1,0,0)])
    if mm(1,1,0)>mm(0,0,0):   # T1 before T2, hub t=lo, T3 at hi (later)
        if ga[0]>ga[1] and all(mm(1,0,u)>=mm(2,0,u) for u in(0,1)) and mm(2,0,0)>=mm(2,1,0): chk('Jm',[(0,0,0),(0,1,1),(1,2,0)])
        if be[0]>be[1] and mm(0,0,0)>=mm(0,1,0) and all(mm(1,0,u)>=mm(0,0,u) for u in(0,1)): chk('Km',[(0,0,0),(0,1,1),(1,0,2)])
print('lemma: [cases, failures, pairwise free among every 5th]',R)
