# special position (small integers): members before, and after one small move with later shift. B521 exact
import random,time
from fractions import Fraction as Fr
from collections import Counter
from trace import ev,trace,Tie
rng=random.Random(4); st=Counter(); t0=time.time()
def members(P,Q,X):
    # candidate heights: all intersections of lines from {p=p'},{q=q'},{F_x^{pq}=0}; sample between
    H=set(); act=set()
    L=[tuple(a-b for a,b in zip(p,r)) for i,p in enumerate(P) for r in P[:i]]+[tuple(a-b for a,b in zip(p,r)) for i,p in enumerate(Q) for r in Q[:i]]
    Z=[(p[0]+t*q[0],p[1]+t*q[1],p[2]+t*q[2]-h) for p in P for q in Q for t,h in X]
    Z=list(set(Z)); 
    for i,a in enumerate(Z):
        for b in L+Z[:i]:
            d=a[0]*b[1]-a[1]*b[0]
            if d: H.add(Fr(-(a[0]*b[2]-a[2]*b[0]))/d)
    H=sorted(H); hs=[H[0]-1]+[(a+b)/2 for a,b in zip(H,H[1:])]+[H[-1]+1] if H else [Fr(0)]
    M=set()
    for y in hs:
        g=None
        for t,h in X:
            m=max(-((p[1]+t*q[1])*y+p[2]+t*q[2]-h)/(p[0]+t*q[0]) for p in P for q in Q)
            g=m if g is None else min(g,m)
        v=(g,y); f=[ev(p,v) for p in P]; q=[ev(r,v) for r in Q]; F=[min(f)+t*min(q)-h for t,h in X]
        assert max(F)==0
        a=[i for i,z in enumerate(f) if z==min(f)];b=[i for i,z in enumerate(q) if z==min(q)];c=[i for i,z in enumerate(F) if z==0]
        if len(a)==len(b)==len(c)==1: M.add((a[0],b[0],c[0]))
        else: st['nonstrict points']+=1
    return M
while time.time()-t0<70:
    n=rng.choice([2,3,4]); I=lambda a,b:Fr(rng.randint(a,b))
    P=[(I(1,3),I(1,3),I(-2,2)) for _ in range(n)];Q=[(I(1,3),-I(1,3),I(-2,2)) for _ in range(n)];X=[(Fr(rng.choice([1,2,3,4]),rng.choice([1,2,3])),I(-3,3)) for _ in range(n)]
    M=members(P,Q,X)
    ok=False
    for e in (10**5,10**8,10**11):
        z=lambda:Fr(rng.randint(-999,999),1000*e)
        P2=[tuple(c+z() for c in p) for p in P];Q2=[tuple(c+z() for c in q) for q in Q];X2=[(t+z(),h+z()) for t,h in X]
        try: S=trace(P2,Q2,X2)
        except Tie: st['tie']+=1; continue
        if M<={s[:3] for s in S}: ok=True;break
    st['conf']+=1; st['members']+=len(M); st['kept' if ok else 'LOST']+=1
    if st['ctl']<300: # control: big move
        P3=[tuple(c+Fr(rng.randint(-999,999),1500) for c in p) for p in P]; P3=[(max(a,Fr(1,9)),max(b,Fr(1,9)),c) for a,b,c in P3]
        st['ctl']+=1
        try: st['ctl lost']+= not M<={s[:3] for s in trace(P3,Q2,X2)}
        except Tie: pass
print(st)
