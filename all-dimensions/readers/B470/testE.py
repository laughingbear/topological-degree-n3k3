# ADDENDUM (I),(II) on random shapes of both signs of d; (III) exact
src=open('testB.py').read().split("t0=time.time()")[0]
a="    if S[5]<0:\n        P=[[-p[0]]+p[1:] for p in P]; return run(P,C,kind)\n"
b="    cnt[kind]+=1\n"
assert a in src and b in src
src=src.replace(a,"").replace(b,b+"    extra(K,r,V,E,I,F,G,q,na,d,x,w)\n",1)
exec(src)
def extra(K,r,V,E,I,F,G,q,na,d,x,w):
    pt=defaultdict(int); Ev=defaultdict(set); Fv=defaultdict(int); qv=defaultdict(int)
    for f,D,c in r:
        for t in itertools.combinations(f,3):
            pt[frozenset(t)]+=D>0
            for v in t: Ev[v].add(frozenset(t))
        for v in f: Fv[v]+=1; qv[v]+=D<0
    sl=[pt[t]-1-2*w[t] for t in pt]; assert min(sl)>=0 and len(pt)==G
    assert 32*d==20*E+2*I-70*V+152-2*q-2*(na[0]+na[2]+na[4])-2*sum(sl)
    for v in range(V): assert 8*w[frozenset([v])]<=4*Fv[v]-len(Ev[v])-qv[v]
    assert sum(map(len,Ev.values()))==3*G and 2*x>=-q and 40*d<=20*F-3*G-q<=14*F-6*V+12
    cnt['sign d %d'%sg(d)]+=1
t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    for kind in('random','cyclic','missing','join'):
        P=shape(kind)
        if len(P)<7: continue
        K=hull(P)
        if K is None: continue
        run(P,[rvec(5) for _ in P] if random.random()<.4 else climb(K,len(P),50),kind)
print('(I),(II):',{k:v for k,v in cnt.items()})
def rank(M):
    M=[[Fr(x) for x in r] for r in M]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            z=M[i][c]/M[r][c]; M[i]=[x-z*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
def inchull(P):     # exact incremental hull
    F={}
    cen=[sum(P[i][k] for i in range(6))/6 for k in range(5)]
    def mk(f):
        A,B=plane([P[i] for i in f]); s=sg(sum(x*y for x,y in zip(A,cen))+B); assert s
        F[f]=(A,B,s)
    for y in range(6): mk(tuple(x for x in range(6) if x!=y))
    for i in range(6,len(P)):
        z={f:sg(sum(x*y for x,y in zip(A,P[i]))+B)*s for f,(A,B,s) in F.items()}; assert 0 not in z.values()
        vis=[f for f in z if z[f]<0]; rc=defaultdict(int)
        for f in vis:
            del F[f]
            for r in itertools.combinations(f,4): rc[r]+=1
        for r,c in rc.items():
            if c==1: mk(r+(i,))
    return certify(P,list(F),range(len(P)))
for n in range(2,7):
    A=[(x*x,-2*x,0,1,0,0) for x in range(n)]; B=[(y*y,0,-2*y,0,1,0) for y in range(n)]
    zs=list(range(-2*(n-1),1)); Cc=[(z*z,2*z,2*z,1,1,2) for z in zs]; W=A+B+Cc; V=len(W)
    assert V==4*n-1 and n*n*16>V*V and rank(W)==6
    T=[]; tot=[0]*6
    for i in range(n):
        for j in range(n):
            f=(1,i,j,i*i,j*j,i*j); tot=[s+t for s,t in zip(tot,f)]
            val=[sum(s*t for s,t in zip(f,w)) for w in W]; assert min(val)==0
            z=[k for k in range(V) if val[k]==0]
            assert z==[i,n+j,2*n+zs.index(-i-j)] and rank([W[k] for k in z])==3; T.append(frozenset(z))
    assert all(len(s&t)<=1 for s,t in itertools.combinations(T,2)) and set().union(*T)==set(range(V))
    L=[sum(s*t for s,t in zip(tot,w)) for w in W]; assert min(L)>0
    # projective chart: 5 coordinates that keep dimension 5
    pts=[[Fr(x,l) for x in w] for w,l in zip(W,L)]
    ch=next(c for c in itertools.combinations(range(6),5) if rank([[p[k] for k in c]+[1] for p in pts])==6)
    for ex in range(5,16):
        P=[[p[k]+Fr(random.randint(-10**4,10**4),10**(4+ex)) for k in ch] for p in pts]
        K=inchull(P); 
        if K is None: continue
        tri={frozenset(t) for f in K for t in itertools.combinations(f,3)}
        if all(t in tri for t in T): break
    else: raise SystemExit('III fails n=%d'%n)
    print('(III) n',n,'V',V,'triangles',len(T),'facets after move',len(K),'move 1e-%d'%ex,flush=True)
