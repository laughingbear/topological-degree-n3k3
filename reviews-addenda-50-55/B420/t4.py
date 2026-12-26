# small checks: Lemma 6/C formula (exact), Prop 5 (float), M3 embedding (exact), helper 6 "any two can be faces" (exact LP cert)
from fractions import Fraction as Fr
import random, math
rng=random.Random(5); r=lambda k:Fr(rng.randint(-k,k),rng.randint(1,5))
bad=eq=0
for _ in range(20000):
    br=sorted({r(20) for _ in range(rng.randint(0,5))}); be=[Fr(rng.randint(1,20),rng.randint(1,9)) for _ in br]
    s0=Fr(-rng.randint(0,9),3)-Fr(1,9)
    pi=lambda u:s0*u-sum(b*max(u-a,0) for a,b in zip(br,be))
    um,up=sorted((r(20),r(20))); ub=(um+up)/2; b=abs(r(6)); u0=ub+b
    C=pi(ub)-(pi(um)+pi(up))/2
    Cs=sum(b_*min(a-um,up-a)/2 for a,b_ in zip(br,be) if um<a<up)
    eq+=C==Cs
    gm,gp=pi(um)+r(3),pi(up)+r(3)
    e=max(abs(gm-pi(um)),abs(gp-pi(up)),abs((gm+gp)/2-pi(u0)))
    S=-s0+sum(b_ for a,b_ in zip(br,be) if a<u0)
    bad+=C>2*e+S*b
print("Lemma 6 violations",bad,"C equals the stated lower bound in",eq,"of 20000")
for n in (8,16,40,100):
    a,b=(0.,0.),(1.,.137); tot=0; cs=[(math.cos(2*math.pi*(i+.31)/n),math.sin(2*math.pi*(i+.31)/n)) for i in range(n)]
    walls=[2*math.pi*(i+.81)/n+math.pi for i in range(n)]
    for w in walls:
        th=lambda s:math.atan2(a[1]+s*math.sin(w)-b[1],a[0]+s*math.cos(w)-b[0])
        t0=math.atan2(-b[1],-b[0]); d=(w-t0+math.pi)%(2*math.pi)-math.pi
        k=sum(1 for x in walls if 0<((x-t0+math.pi)%(2*math.pi)-math.pi)*(1 if d>0 else -1)<abs(d))
        tot+=2*min(k,n-1)+2
    print("Prop5 n",n,"sum",tot,"n^2/4",n*n/4)
# M3 embedding
import t3
kept=tot=0
for _ in range(60):
    n=rng.randint(2,5); P,Q,_x=t3.inst(rng,n,0); 
    # hubs: y1+y2+w.eta ; f+g - w1*v1 - w2*v2 <= 0  (eta=(v,1), w3=0)
    W=[(rng.randint(-9,9),rng.randint(-9,9)) for _ in range(n)]; W=list(dict.fromkeys(W))
    c0=rng.randint(-30,30); P=[(a,b,c-c0) for a,b,c in P]
    mem=[]
    for i,p in enumerate(P):
        for j,q in enumerate(Q):
            for x,w in enumerate(W):
                F=(p[0]+q[0]-w[0],p[1]+q[1]-w[1],p[2]+q[2])
                I=[t3.sub(z,p) for k,z in enumerate(P) if k!=i]+[t3.sub(z,q) for k,z in enumerate(Q) if k!=j]
                I+=[(-(p[0]+q[0]-z[0]),-(p[1]+q[1]-z[1]),-(p[2]+q[2])) for k,z in enumerate(W) if k!=x]
                if t3.seg(F,I): mem.append((i,j,x))
    if not mem: continue
    e=Fr(1,10**7)
    P2=[(p[0]+1/e,p[1],p[2]) for p in P]; Q2=[(q[0]-1/e,q[1],q[2]) for q in Q]
    # new hub y1+(1+e w1)y2+w2*eta2 : f+t g - w2 v2 <=0
    for (i,j,x) in mem:
        p,q=P2[i],Q2[j]; fn=lambda p,q,w:(p[0]+(1+e*w[0])*q[0],p[1]+(1+e*w[0])*q[1]-w[1],p[2]+(1+e*w[0])*q[2])
        I=[t3.sub(z,p) for k,z in enumerate(P2) if k!=i]+[t3.sub(z,q) for k,z in enumerate(Q2) if k!=j]
        I+=[tuple(-z for z in fn(p,q,w)) for k,w in enumerate(W) if k!=x]
        kept+=bool(t3.seg(fn(p,q,W[x]),I)); tot+=1
print("M3 with flat hubs -> flat transversal form: kept",kept,"of",tot)
