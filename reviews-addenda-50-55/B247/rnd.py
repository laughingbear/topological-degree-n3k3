from my import *
from functools import cmp_to_key
from collections import Counter
import time
rng=random.Random(7)
def polyQ(r,S):
    while 1:
        ang=sorted(rng.uniform(0,2*math.pi) for _ in range(r)); Q=[(round(S*math.cos(t)),round(S*math.sin(t))) for t in ang]
        if len(set(Q))==r and all((Q[i-1][0]-Q[i-2][0])*(Q[i][1]-Q[i-1][1])-(Q[i-1][1]-Q[i-2][1])*(Q[i][0]-Q[i-1][0])>0 for i in range(r)): return Q
def hull(pts): # lower hull, pts sorted by abscissa (distinct), returns list of labels
    H=[]
    for q in pts:
        while len(H)>1 and (H[-1][0]-H[-2][0])*(q[1]-H[-2][1])-(H[-1][1]-H[-2][1])*(q[0]-H[-2][0])<=0: H.pop()
        H.append(q)
    return H
st=Counter()
def analyse(P,W,T,Q):
    "plane picture on every row; returns nothing, asserts (2a),(2b),Lemma N (full pieces, free speeds), row sums, picture"
    a,N,r=len(P),len(W),len(Q);V=vecs(P,W,T,Q);al=sorted(p[0] for p in P);idx={p:i+1 for i,p in enumerate(al)}
    face_seen=set()
    for j in range(r):
        q=Q[j];C=[(k[0]-q[0],k[1]-q[1]) for i,k in enumerate(Q) if i!=j]
        L=[(p[0],p[1],p[2],0,i) for i,p in enumerate(P)]+[(w[0],w[1]-t*q[0],w[2]-t*q[1],1,i) for i,(w,t) in enumerate(zip(W,T))]
        R=[]
        for v in C:
            for s in(1,-1):
                c=(-s*v[1],s*v[0])
                if all(dot(u,c)>=0 for u in C): R.append(c)
        lo,hi=[R[0],next(z for z in R if z[0]*R[0][1]!=z[1]*R[0][0])]
        if lo[0]*hi[1]-lo[1]*hi[0]<0: lo,hi=hi,lo
        ev=[lo,hi]
        for A,B,D in combinations(L,3):
            if A[3]==B[3]==D[3]: 
                pass
            u=((B[0]-A[0])*(D[1]-A[1])-(D[0]-A[0])*(B[1]-A[1]),(B[0]-A[0])*(D[2]-A[2])-(D[0]-A[0])*(B[2]-A[2]))
            for c in ((-u[1],u[0]),(u[1],-u[0])):
                if any(c) and all(dot(v,c)>0 for v in C): ev.append(c)
        ev.sort(key=cmp_to_key(lambda x,y:-1 if x[0]*y[1]-x[1]*y[0]>0 else (1 if x[0]*y[1]-x[1]*y[0]<0 else 0)))
        rec=[]
        for x,y in zip(ev,ev[1:]):
            if x[0]*y[1]-x[1]*y[0]==0: continue
            mx=max(map(abs,x));my=max(map(abs,y)); e=(x[0]*my+y[0]*mx,x[1]*my+y[1]*mx)
            H=hull(sorted((z[0],z[1]*e[0]+z[2]*e[1],z[3],z[4]) for z in L))
            rt={};lf={}
            for s,t in zip(H,H[1:]):
                if s[2]==1 and t[2]==0: rt[s[3]]=t[3]
                if s[2]==0 and t[2]==1: lf[t[3]]=s[3]
            rec.append((rt,lf))
        for side in (0,1):
            m={x:(sum(z<W[x][0] for z in al) if side==0 else sum(z>W[x][0] for z in al)) for x in range(N)}
            c=lambda p: idx[P[p][0]] if side==0 else a+1-idx[P[p][0]]
            for S in rec:
                S=S[side]; 
                for x,p in S.items(): assert c(p)>m[x]; face_seen.add((p,x,j))
                assert len({m[x] for x in S})==len(S); assert sum(c(p)-m[x] for x,p in S.items())<=a
            full=[x for x in range(N) if all(x in S[side] for S in rec)]
            M=sorted(m[x] for x in full); assert len(set(M))==len(M)
            for x in full:
                nx=min([z for z in M if z>m[x]],default=a); st['full']+=1
                for S in rec: assert m[x]<c(S[side][x])<=nx; st['eqnext']+=(c(S[side][x])==nx<a)
    # picture = faces in R^5
    F={(p,x,j) for p in range(a) for x in range(N) for j in range(r) if member(V,p,x,j)}
    assert F==face_seen,(F^face_seen); st['faces']+=len(F)
    ch=changes(V); st['shapes']+=1; st['changes']+=len(ch)
    pr=Counter(k[1:3] for k in ch); st['maxpair']=max([st['maxpair'],*pr.values()])
    for v in pr.values(): assert v<=2*min(a,r)
    for (k,v) in Counter((k[1],k[2],k[3]) for k in ch).items(): assert v<=2
    for (k,v) in Counter((k[1],k[2],k[0]) for k in ch).items(): assert v<=2
    b=6*N-12 if N>2 else 2*(N==2)
    for v in Counter(k[3] for k in ch).values(): assert v<=b
    for v in Counter(k[0] for k in ch).values(): assert v<=b
    return ch
t0=time.time()
while time.time()-t0<70:
    S=10**5;a,N,r=rng.randint(4,8),rng.randint(2,8),rng.randint(3,7)
    k=rng.choice([.3,1]);P=[tuple(round(rng.gauss(0,S)) for _ in range(3)) for _ in range(a)];W=[tuple(round(rng.gauss(0,S*k)) for _ in range(3)) for _ in range(N)]
    analyse(P,W,[rng.randint(1,12) for _ in W],polyQ(r,S*rng.choice([.1,.5,1])))
print('free speeds',dict(st))
# speeds in one separating hyperplane: t = c + l.w, c + l.p>0, l.q<1  (l.q uses q=(0,q'))
s2=Counter();t0=time.time()
while time.time()-t0<25:
    a,N,r=rng.randint(4,9),rng.randint(2,8),rng.randint(3,9);K=40;S=1000
    P=[tuple(round(rng.gauss(0,S)) for _ in range(3)) for _ in range(a)];W=[tuple(round(rng.gauss(0,S*rng.choice([.4,1]))) for _ in range(3)) for _ in range(N)]
    Q=polyQ(r,S); l=[rng.randint(-9,9) for _ in range(3)];Lq=max(dot(l[1:],q) for q in Q)
    # scale: l' = l/D with D>Lq ; multiply t by D and shrink q by D -> keep integers: use q/D via y2 scaling: vectors (1,tD,w),(0,D,q)
    D=max(Lq,0)+rng.randint(1,3000); c=max(-dot(l,z) for z in P+W)+rng.randint(1,3000)
    T=[c+dot(l,w) for w in W]     # true speed T/D, all >0; c+l.p>0
    A,B,X=vecs(P,W,T,Q); B=[(0,D,*b[2:]) for b in B]
    V=(A,B,X); ch=changes(V); pr=Counter(k[1:3] for k in ch)
    s2['shapes']+=1;s2['changes']+=len(ch);s2['distinct speeds']+=len(set(T))
    s2['maxpair']=max([s2['maxpair'],*pr.values()]); assert len(ch)<=(6*N-12 if N>2 else 2)
print('hyperplane speeds: total changes always <= 6N-12 (2 for N=2)',dict(s2))
# S3 sharp for a != r: add points hugging existing corners
def f(R,th): return (round(R*math.cos(th)),round(R*math.sin(th)))
S=10**9
for a,r in ((5,9),(9,5),(6,13),(12,7)):
    m=min(a,r);th=lambda i:2*math.pi*i/m
    Q=[f(S,th(i%m)+(i//m)*1e-3) for i in range(r)]
    P=[(2*S+i,*f(2*S,th(i%m)+math.pi/m+(i//m)*1e-3)) for i in range(a)]
    print('S3 sharp a,r',a,r,'changes',len(changes(vecs(P,[(0,0,0),(S,0,0)],[4,1],Q))),'bound',2*m)
