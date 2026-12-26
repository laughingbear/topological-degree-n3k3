import random,sys
from fractions import Fraction as F
from geo import *
def levels(iv):
    # iv: open intervals (lo,hi) of a half circle as pairs of slopes; greedy number of disjoint ones
    n=0;end=None
    for lo,hi in sorted(iv,key=lambda t:t[1]):
        if end is None or lo>=end: n+=1;end=hi
    return n
INF=10**30
def eta(face): # range of f = -y1/y5 on the part y5>0 and on the part y5<0; returns dict sign->(lo,hi) in f, None if absent
    out={}
    a,b=face
    for s in(1,-1):
        pts=[r for r in(a,b) if s*r[4]>0]
        if not pts: continue
        vals=[-r[0]/(s*r[4]) for r in pts]
        if len(pts)==1:
            o=b if pts[0] is a else a
            # other border has y5 of other sign or 0: go to y5=0 there
            z=[o[i]*abs(pts[0][4])+pts[0][i]*abs(o[4]) for i in range(5)] if o[4]*s<0 else o
            vals.append(-INF if z[0]>0 else INF if z[0]<0 else vals[0])
        out[s]=(min(vals),max(vals))
    return out
def pp_direct(P,Q,H,ip,iq,ix,v):
    ev=lambda c:c[0]*v[0]+c[1]*v[1]+c[2]
    pv=[ev(c) for c in P];qv=[ev(c) for c in Q];f,g=min(pv),min(qv)
    return pv.count(f)==1 and pv[ip]==f and qv.count(g)==1 and qv[iq]==g and all((f+t*g==h) if k==ix else f+t*g<h for k,(t,h) in enumerate(H))
def allfaces(P,Q,A):
    V=P+Q+A;n,m=len(P),len(Q);out={}
    for i in range(n):
        for j in range(m):
            for k in range(len(A)):
                f=face(V,(i,n+j,n+m+k))
                if f: out[i,j,k]=f
    return out
tot=kept=pos=neg=both=direct=0; sm=[];fb=0;worst=0
for seed in range(24):
    rd=random.Random(seed);n=4+seed%3;R=30
    P=[[rd.randint(-R,R) for _ in range(3)] for _ in range(n)];Q=[[rd.randint(-R,R) for _ in range(3)] for _ in range(n)]
    B=[[rd.randint(-2*R,2*R),rd.randint(-2*R,2*R),0] for _ in range(n)]
    C0=[(1,0,*p) for p in P];B0=[(0,1,*q) for q in Q];t0=1
    A0=[(1,t0,*b) for b in B]
    F0=allfaces(C0,B0,A0)
    ep=F(1,64)
    while True:
        # PP form after x3 -> x3-(x2-t0 x1)/ep, slots (x1,x2,x3',x4',h) with w2 = h
        P1=[(p[0]+F(t0)/ep,p[2],p[1]) for p in P];Q1=[(q[0]-1/ep,q[2],q[1]) for q in Q];H1=[(t0+ep*b[0],F(b[1])) for b in B]
        C1=[(1,0,*p) for p in P1];B1=[(0,1,*q) for q in Q1];A1=[(1,t,0,0,h) for t,h in H1]
        F1=allfaces(C1,B1,A1)
        if set(F0)<=set(F1) and all(t>0 for t,h in H1): break
        ep/=64
    tot+=len(F0);kept+=len(set(F0)&set(F1))
    per={}
    for key in F1:
        a,b=F1[key]; e=eta(F1[key]); assert e
        pos+=(1 in e);neg+=(-1 in e);both+=(len(e)==2)
        for w in(1,2,5):
            y=[a[i]*w+b[i] for i in range(5)]
            s=1 if y[4]>0 else -1
            if y[4]==0: continue
            y=[c/abs(y[4]) for c in y]
            PS=[(p[0],p[1],s*p[2]) for p in P1];QS=[(q[0],q[1],s*q[2]) for q in Q1];HS=[(t,s*h) for t,h in H1]
            assert pp_direct(PS,QS,HS,*key,(y[2],y[3])),(key,s); direct+=1
        if 1 in e: per.setdefault(key[2],[]).append((key,e[1]))
    # one family at eta5>0: greedy edge-disjoint, then bound with L = sum of d_x
    used=set();fam=[]
    L=[(k,i) for l in per.values() for k,i in l];rd.shuffle(L)
    for (i,j,k),iv in L:
        s={('pq',i,j),('px',i,k),('qx',j,k)}
        if not s&used: used|=s;fam.append((k,iv))
    Lx=sum(levels([iv for k,iv in fam if k==x]) for x in range(n))
    if fam:
        bound=2*(2*n*n*Lx)**.5+2*n; worst=max(worst,len(fam)/bound); assert len(fam)<=bound
print('M3 hub-planar faces',tot,'kept in PP form',kept,'; PP faces with eta5>0',pos,'<0',neg,'both',both,'; direct PP tests',direct,'; max family/bound',round(worst,3))
