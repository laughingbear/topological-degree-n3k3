# test of P1': sectors round an axis, inner heights, circles of length 3,4,5 (float LP, own program)
import numpy as np, sys, time
from itertools import combinations
from scipy.spatial import ConvexHull
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time()
def circle(P,ms):
    L=len(ms); n=4+6*L
    Ae=np.zeros((4*L,n)); c=np.zeros(n)
    for i in range(L):
        j=(i+1)%L
        Ae[4*i:4*i+4,:4]=-np.eye(4)
        for q in range(3):
            Ae[4*i:4*i+4,4+6*i+q]=P[ms[i][q]]
            Ae[4*i:4*i+4,4+6*j+3+q]=-P[ms[j][q]]
            if ms[i][q] not in ms[j]: c[4+6*i+q]=-1
            if ms[j][q] not in ms[i]: c[4+6*j+3+q]=-1
    A=np.zeros((1,n));A[0,4:]=1
    r=linprog(c,A_ub=A,b_ub=[1],A_eq=Ae,b_eq=np.zeros(4*L),bounds=[(None,None)]*4+[(0,None)]*(6*L),method='highs')
    return -r.fun if r.status==0 else None
stat={}
while time.time()-t0<T:
    k=int(rng.integers(3,5)); 
    ang=np.sort(rng.uniform(0,2*np.pi,k)); 
    gaps=np.diff(np.append(ang,ang[0]+2*np.pi))
    if gaps.max()>2.8 or gaps.min()<.4: continue
    d=np.c_[np.cos(ang),np.sin(ang)]
    P=[];f=[]
    for i in range(k):
        f.append([])
        for _ in range(3):
            r=rng.uniform(.3,3); f[i].append(len(P)); P.append([*(r*d[i]),rng.uniform(-1.5,1.5),1])
    inn=[]
    for i in range(k):
        inn.append([])
        for _ in range(int(rng.integers(2,6))):
            u,w=rng.uniform(.05,2,2); inn[i].append(len(P)); P.append([*(u*d[i]+w*d[(i+1)%k]),rng.uniform(-1.5,1.5),1])
    P=np.array(P)
    good=[];allm=[]
    for i in range(k):
        X=np.array(f[i]+f[(i+1)%k]+inn[i]); Q=P[X,:3]
        he=set()
        for s in ConvexHull(Q).simplices:
            for a,b in combinations(s,2): he.add(frozenset((X[a],X[b])))
        h=rng.uniform(0,1,len(X))*rng.choice([.2,1,3])+ (Q**2).sum(1)*rng.choice([0,.3,1])
        ch=ConvexHull(np.c_[Q,h]); tr=set()
        for s,e in zip(ch.simplices,ch.equations):
            if e[3]<-1e-9:
                for t in combinations(sorted(X[s]),3): tr.add(t)
        tr=list(tr)
        ed=lambda t: any(frozenset(p) in he for p in combinations(t,2))
        allm.append(tr); good.append([t for t in tr if not ed(t)])
    for kind,src in (('nohull',good),('any',allm)):
        for _ in range(25 if kind=='nohull' else 6):
            L=int(rng.choice([3,3,4,5])) if k==3 else int(rng.choice([4,4,5]))
            seq=list(range(k))+list(rng.integers(0,k,L-k)); seq.sort()
            if rng.random()<.5: seq=seq[::-1]
            if any(not src[p] for p in seq): continue
            # prefer members with corners on the shared half planes
            ms=[]
            for p in seq:
                c=[src[p][int(rng.integers(len(src[p])))] for _ in range(4)]
                sh=set(f[p]+f[(p+1)%k]); ms.append(max(c,key=lambda t:len(sh&set(t))))
            if len(set(ms))<len(ms): continue
            val=circle(P,ms); key=(kind,L); a=stat.setdefault(key,[0,0,0.])
            a[0]+=1
            if val is None: print("LP fail"); continue
            if val>1e-7: a[1]+=1; a[2]=max(a[2],val)
print(stat)
