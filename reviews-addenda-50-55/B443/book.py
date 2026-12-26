# P1' contrapositive: k pieces round a common segment ab, two members per piece that do not cross (=> common inner heights exist).
# nohull: no member has a hull edge of its piece -> P1' predicts no circle of length 2k (nor k). hull: circles allowed.
src=open('p1prime2.py').read().split('stat={}')[0].replace('sys.argv[1]','"5"').replace('sys.argv[2]','"1"')
exec(src)
def common2(P,s,t): return circle(P,[s,t])<1e-8
stat={}; T=80; t0=time.time()
while time.time()-t0<T:
    k=3; L=2*k
    ang=np.sort(rng.uniform(0,2*np.pi,k)); gaps=np.diff(np.append(ang,ang[0]+2*np.pi))
    if gaps.max()>2.8: continue
    d=np.c_[np.cos(ang),np.sin(ang)]; P=[[0,0,1.,1],[0,0,-1.,1]]; f=[]
    for i in range(k):
        r=rng.uniform(.5,3); f.append(len(P)); P.append([*(r*d[i]),rng.uniform(-1.5,1.5),1])
    X=[]
    for i in range(k):
        x=[0,1,f[i],f[(i+1)%k]]
        for _ in range(6):
            u,w=rng.uniform(.02,1.2,2); x.append(len(P)); P.append([*(u*d[i]+w*d[(i+1)%k]),rng.uniform(-2.5,2.5),1])
        X.append(x)
    P=np.array(P); he=[]
    for x in X:
        s0=set()
        for s in ConvexHull(P[x,:3]).simplices:
            for a,b in combinations(s,2): s0.add(frozenset((x[a],x[b])))
        he.append(s0)
    tri=[list(combinations(sorted(x),3)) for x in X]
    nh=[[t for t in tri[i] if not any(frozenset(p) in he[i] for p in combinations(t,2))] for i in range(k)]
    for kind,S in (('nohull',nh),('hull',tri)):
        B=[[t for t in S[i] if 1 in t and (kind=='hull' or 0 not in t)] for i in range(k)]
        A=[[t for t in S[i] if 0 in t and (kind=='hull' or 1 not in t)] for i in range(k)]
        if any(not B[i] or not A[i] for i in range(k)): continue
        for _ in range(8):
            ms=[]
            for i in range(k):
                for _ in range(6):
                    s,t=B[i][int(rng.integers(len(B[i])))],A[i][int(rng.integers(len(A[i])))]
                    if s!=t and common2(P,s,t): break
                else: break
                ms+=[s,t]
            if len(ms)<L or len(set(ms))<L: continue
            v=circle(P,ms); a=stat.setdefault(kind,[0,0]); a[0]+=1; a[1]+=v>1e-7
            # power: same members but the noncrossing condition dropped
            ms2=[]
            for i in range(k): ms2+=[B[i][int(rng.integers(len(B[i])))],A[i][int(rng.integers(len(A[i])))]]
            if len(set(ms2))==L:
                v=circle(P,ms2); a=stat.setdefault(kind+' crossing allowed',[0,0]); a[0]+=1; a[1]+=v>1e-7
print(stat)
