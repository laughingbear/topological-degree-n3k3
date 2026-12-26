# exact test of Lemma 1 (A),(B), Lemma 2, 2', 3, count of Theorem 4 on given files and random (+) configurations. fractions only
from alt import *
from fractions import Fraction as F
import random,sys
from glueX import sep
import zz
ev=lambda p,v:p[0]*v[0]+p[1]*v[1]+p[2]
def bpts(W):  # wall crossing points recomputed exactly from consecutive cells
    pass
def cross(P,Q,X,m,m2):
    """point of G between consecutive cells m,m2: solve hub line and wall line"""
    t,h=X[m[2]];A=[P[m[0]][r]+t*Q[m[1]][r] for r in range(3)];A[2]-=h
    if m[0]!=m2[0]:B=[P[m[0]][r]-P[m2[0]][r] for r in range(3)]
    else:B=[Q[m[1]][r]-Q[m2[1]][r] for r in range(3)]
    D=A[0]*B[1]-A[1]*B[0];return ((-A[2]*B[1]+A[1]*B[2])/D,(-A[0]*B[2]+A[2]*B[0])/D)
def rev(C):
    P,Q,X=C;return [(q[0],-q[1],q[2]) for q in Q],[(p[0],-p[1],p[2]) for p in P],[(1/t,h/t) for t,h in X]
def check(C,Y=F(-10**6)):
    P,Q,X=C;W=trace(P,Q,X,Y=Y);f=lambda v:min(ev(p,v) for p in P);g=lambda v:min(ev(q,v) for q in Q)
    walls=collections.defaultdict(list)
    for (m,_,_),(m2,_,_) in zip(W,W[1:]):
        if m[0]!=m2[0]:
            a=cross(P,Q,X,m,m2);assert ev(P[m[0]],a)==f(a)==ev(P[m2[0]],a);walls[tuple(sorted((m[0],m2[0])))].append(a)
    n=0;mx=0;tight=0
    bs=[(v,m) for m,v,u in W]
    for i,(v,m) in enumerate(bs):
        assert ev(P[m[0]],v)==f(v) and ev(Q[m[1]],v)==g(v)
    for (i,i2),A in walls.items():
        if len(A)<2:continue
        p=P[i];D=((A[-1][0]-A[0][0])/(A[-1][1]-A[0][1]),F(1));pD=p[0]*D[0]+p[1];assert pD>0
        seq={}
        for v,m in bs:
            if not A[0][1]<v[1]<A[-1][1]:continue
            c=(A[0][0]+(v[1]-A[0][1])*D[0],v[1])
            if v[0]<=c[0]:continue
            q=Q[m[1]];u=ev(P[m[0]],v);k=(u-ev(p,A[0]))/pD;z=(A[0][0]+k*D[0],A[0][1]+k)
            assert ev(q,z)<ev(q,v),('LEMMA 1 FAILS',i,i2,m);n+=1
            seq.setdefault(m[1],[]).append(v[1])
        for q,S in seq.items():
            w=sorted([(a[1],0) for a in A]+[(s,1) for s in S]);r=1+sum(x[1]!=y[1] for x,y in zip(w,w[1:]));mx=max(mx,r)
            assert r<5,'LEMMA 2 FAILS'
    return n,mx,len(W),W
def ran(rng,n,mode):
    e=lambda s:F(10)**0*F(rng.randint(1,10**6),10**6)*F(2)**rng.randint(-s,s)
    if mode==0:
        s=rng.choice([0,2,6,12]);return [(e(s),e(s),F(rng.randint(-10**4,10**4),100)*F(2)**rng.randint(0,s)) for _ in range(n[0])],[(e(s),-e(s),F(rng.randint(-10**4,10**4),100)*F(2)**rng.randint(0,s)) for _ in range(n[1])],[(e(s),F(rng.randint(-10**4,10**4),100)*F(2)**rng.randint(0,s)) for _ in range(n[2])]
    # tangent planes / tangent hubs, so that nearly all pieces are active
    s=rng.choice([1,2,4]);R=lambda:(F(rng.randint(-1000,1000),1000),F(rng.randint(-1000,1000),1000))
    def tp(sg):
        g=(e(s),sg*e(s));v=R();return g,v
    k=F(rng.randint(1,40),10)
    P=[];Q=[]
    for _ in range(n[0]):
        v=R();g=(2*k-k*v[0],2*k-k*v[1]);P.append((g[0],g[1],2*k*(v[0]+v[1])-k*(v[0]**2+v[1]**2)/2-g[0]*v[0]-g[1]*v[1]))
    for _ in range(n[1]):
        v=R();g=(2*k-k*v[0],-2*k-k*v[1]);Q.append((g[0],g[1],2*k*(v[0]-v[1])-k*(v[0]**2+v[1]**2)/2-g[0]*v[0]-g[1]*v[1]))
    X=[]
    for _ in range(n[2]):
        u=F(rng.randint(-3000,3000),1000)*k;c=F(rng.randint(1,30),100)/k;sl=1+c*(u+3*k)  # pi = -(u + c/2 (u+3k)^2)
        X.append((1/sl,u-(u+c*(u+3*k)**2/2)/sl))
    return P,Q,X
if __name__=='__main__':
    import glob,time
    tot=0;mx=0;nc=0
    if sys.argv[1]=='files':
        fs=[f for f in sys.argv[2:]]
        for fn in fs:
            C=load(fn)
            for c in (C,rev(C)):
                n,m,l,W=check(c);tot+=n;mx=max(mx,m);nc+=1
            print(fn.split('/')[-1],n,m,l,flush=True)
        for N in (4,6):
            A=zz.zplus(N)
            for c in (A,sep(A,zz.rev(A),F(10)**40)):
                for d in (c,rev(c)):n,m,l,W=check(d,Y=-F(10)**9);tot+=n;mx=max(mx,m);nc+=1
            print('Z',N,n,m,l)
    else:
        rng=random.Random(int(sys.argv[2]));T=time.time();h=collections.Counter();bad=0
        while time.time()-T<float(sys.argv[3]):
            n=[rng.randint(3,12) for _ in range(3)];C=ran(rng,n,rng.randint(0,1))
            try:
                n1,m1,l,W=check(C);n2,m2,_,_=check(rev(C))
            except ZeroDivisionError: bad+=1;continue
            tot+=n1+n2;mx=max(mx,m1,m2);nc+=1;h[runs(W)[1][0] if runs(W)[1] else 0]+=1
        print('max runs of wall pairs',dict(sorted(h.items())),'skipped',bad)
    print('configs',nc,'checks of (A)',tot,'max runs wall/east cell',mx)
