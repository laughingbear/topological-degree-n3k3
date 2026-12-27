from up import *
import time
rng=random.Random(int(sys.argv[1]));T0=time.time();lim=float(sys.argv[2])
K={k:0 for k in 'conf times F1bad F2pairs F2bad rawdiff members Atests Abad Bbad Ctests Cbad Hsign Hbad ins22 ins31 hidden twochg flatchart'.split()};Bmax=0;cnt={}
while time.time()-T0<lim:
    s=C(*gen(rng.randint(2,3),rng.randint(2,4),rng.randint(2,3),rng))
    if not s.ok or not s.simple: continue
    K['conf']+=1;n=s.n;Al=list(range(n));walk=[]
    # all of R = everything: F1, F2 on the full circle, raw members
    ed={}
    for i,h in enumerate(s.T):
        K['times']+=1
        L=s.low(Al,h);cnt[len(L)]=cnt.get(len(L),0)+1
        if len(L)!=1:K['F1bad']+=1
        walk.append(L[0] if L else None)
        LL=s.low(Al,h,False)
        if len(set(sum(LL,())))<n:K['hidden']+=1
        for t in LL:
            for e in itertools.combinations(t,2): ed.setdefault(e,set()).add(i)
    m=len(s.T)
    for e,I in ed.items():
        K['F2pairs']+=1
        if sum(1 for i in I if (i+1)%m not in I)>1:K['F2bad']+=1
    rm=s.raw_members();K['members']+=len(rm)
    if rm!=set(walk):K['rawdiff']+=1
    for i in range(m):
        t,u=walk[i-1],walk[i]
        if t!=u:
            if len(set(t)&set(u))!=2:K['twochg']+=1
            q=tuple(sorted(set(t)|set(u)))
            if len(q)==4:
                sn=[(-1)**k*sg(s.d3[q[:k]+q[k+1:]]) for k in range(4)]
                K['ins31' if abs(sum(sn))==2 else 'ins22']+=1
    X=s.idx['X']
    for _ in range(4):
        while 1:
            S=[i for i in s.idx['A']+s.idx['B'] if rng.random()<.6]
            SA=[i for i in S if s.g[i]=='A'];SB=[i for i in S if s.g[i]=='B']
            if SA and SB:break
        R=S+X;pr=[]
        Hs={}
        for i,h in enumerate(s.T):
            L=s.low(R,h);cnt[len(L)]=cnt.get(len(L),0)+1
            if len(L)!=1:K['F1bad']+=1;continue
            t=L[0];a=[c for c in t if s.g[c]=='A'][0];b=[c for c in t if s.g[c]=='B'][0];pr.append((a,b))
            if walk[i]!=t:
                K['Atests']+=1
                if not any(s.side(t,c,h)<0 for c in walk[i] if s.g[c]!='X' and c not in t):K['Abad']+=1
            for a1 in SA:
                for b1 in SB:
                    P=s.low([a1,b1]+X,h);K['Ctests']+=1
                    if len(P)!=1:K['F1bad']+=1;continue
                    pos=True
                    for c in s.idx['A']+s.idx['B']:
                        if c in(a1,b1):continue
                        z=s.side(P[0],c,h);Hs.setdefault((a1,b1,c),[]).append(z)
                        if c in S and z<=0:pos=False
                    if pos!=((a1,b1)==(a,b)):K['Cbad']+=1
        ch=sum(pr[i]!=pr[i-1] for i in range(len(pr)));Bmax=max(Bmax,ch/(2*len(SA)*len(SB)))
        if ch>2*len(SA)*len(SB):K['Bbad']+=1
        # sign changes of H_c in each half circle chart: at most 2
        for q in Hs.values():
            K['Hsign']+=1;hlf=len(q)//2
            for st in range(0,hlf,max(1,hlf//5)):
                w=[q[(st+j)%len(q)] for j in range(hlf)]
                if sum(w[j]!=w[j-1] for j in range(1,hlf))>2:K['Hbad']+=1;break
print(K,'transversal counts',cnt,'B share',round(Bmax,3))
# control: no uphill direction in the plan (signs of v at random)
c2={}
for _ in range(60):
    s=C(*gen(2,3,2,rng,mode='nodir'))
    if not s.ok:continue
    for h in s.T:
        l=len(s.low(range(s.n),h));c2[l]=c2.get(l,0)+1
print('control without separation of X: number of transversal lower faces',c2)
