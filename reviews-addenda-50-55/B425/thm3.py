from b425 import *
def det4(M):
    M=[[Fr(x) for x in r] for r in M]; d=Fr(1)
    for c in range(4):
        p=next((r for r in range(c,4) if M[r][c]!=0),None)
        if p is None: return Fr(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,4):
            f=M[r][c]/M[c][c]
            for k in range(c,4): M[r][k]-=f*M[c][k]
    return d
def build(m,up,M=1,rule=3):
    """returns coords, T, G (oriented). labels ('A',i)..."""
    q=4*(M+m); X={('p',0):(1,0,q*q,q)}
    for j in range(1,m+1): X['B',j]=(1,-(M+j),0,q**(2*j-1)); X['C',j]=(1,M+j,q**(2*j),0)
    S={}; free=[]
    for j in range(1,m):
        for k in range(1,m):
            e=j-k; i=3*(e//3) if rule==3 else 2*(e//2)
            if rule==3 and e%3==2:
                if j==1: i=e+1
                elif 2<=j<=m-2 and 2<=k<=m-2:
                    free.append((j,k)); i=e+1 if (j,k) in up else e-2
                else: i=e-2
            S.setdefault(i,[]).append((j,k))
    for i in S: X['A',i]=(0,0,1,Fr(q)**(2*i))
    T=[];near=0
    def bd(t):
        a,b,c,d=t; return[(b,c,d),(a,d,c),(a,b,d),(a,c,b)]
    for i,cs in S.items():
        F=set()
        for j,k in cs:
            t=(('B',j),('B',j+1),('C',k),('C',k+1)); assert det4([X[v] for v in t])>0
            for f in bd(t):
                r=[g for g in((f[0],f[2],f[1]),(f[2],f[1],f[0]),(f[1],f[0],f[2])) if g in F]
                if r: F.remove(r[0])
                else: F.add(f)
        for f in F:
            s=sg(det4([X['A',i]]+[X[v] for v in f])); assert s
            if s>0: T.append((('A',i),)+f)
            else: near+=1; assert all(v[1]==m for v in f if v[0]=='C') and sum(v[0]=='C' for v in f)==1 or all(v[1]==m for v in f if v[0]=='B') and sum(v[0]=='B' for v in f)==1
    F={}
    for t in T:
        for f in bd(t):
            f=cyc(f); r=cyc((f[0],f[2],f[1]))
            if r in F: del F[r]
            else: assert f not in F; F[f]=1
    return X,T,set(F),free,S
def run(m,nch,M=1,rule=3,allc=False,close=True):
    _,_,G0,free,_=build(m,(),M,rule); rng=random.Random(m)
    ch=[set(),set(free)]+[{f for f in free if rng.random()<.5} for _ in range(nch)] if not allc else [{f for i,f in enumerate(free) if b>>i&1} for b in range(1<<len(free))]
    B=[build(m,c,M,rule) for c in ch]; assert all(b[2]==G0 and set(b[0])==set(B[0][0]) for b in B)
    X=B[0][0]; lab=list(X); ix={v:i for i,v in enumerate(lab)}
    cor={v for t in B[0][1] for v in t}; assert cor=={v for t in G0 for v in t}==set(X)-{('p',0)}, 'corner of T not on G'
    assert all({v for t in b[1] for v in t}==cor for b in B); assert len(cor)<=Fr(8*m,3)+2 or rule==2
    # edge test
    if rule==3:
        for c,b in zip(ch,B):
            E={frozenset((u,v)) for t in b[1] for u in t for v in t}
            for (j,k) in free: assert (frozenset((('B',j),('C',k+1))) in E)==((j,k) in c)
    eps=Fr(1,2)
    def three(eps): 
        p=X['p',0]; 
        def f(v):
            x=X[v]; w=x[0] if v[0]!='A' else eps
            return tuple(Fr(y)/w-z for y,z in zip(x[1:],p[1:]))
        return [f(v) for v in lab]
    allT=set(t for b in B for t in b[1])
    while 1:
        P=three(eps)
        s={sg(vol(P,tuple(ix[v] for v in t))) for t in allT}; s2={sg(det3(*(P[ix[v]] for v in t))) for t in G0}
        if len(s)==1 and len(s2)==1 and 0 not in s|s2: break
        eps/=2
        assert eps>Fr(1,2)**4000
    O=s2.pop(); G=[tuple(ix[v] for v in t) for t in G0]
    if O<0: G=[(a,c,b) for a,b,c in G]
    s=s.pop()
    VG=sum(det3(*(P[v] for v in t)) for t in G)
    TT=[[(lambda u:u if s>0 else (u[0],u[1],u[3],u[2]))(tuple(ix[v] for v in t)) for t in b[1]] for b in B]
    for T,b in zip(TT,B): assert sum(vol(P,t) for t in T)==VG and all(vol(P,t)>0 for t in T)
    # p seen exactly once: one direction test, exact
    for _ in range(5):
        d=tuple(rng.randint(-10**6,10**6) for _ in range(3))
        assert sum(det3(d,P[b],P[c])>0 and det3(P[a],d,P[c])>0 and det3(P[a],P[b],d)>0 for a,b,c in G)==1
    out=(m,'rule',rule,'M',M,'free',len(free),'choices',len(ch),'cornersT',len(cor),'tets T',len(TT[0]),'log2 1/eps',eps.denominator.bit_length()-1)
    if close:
        C=Close(P,G,rng); s_=C.new; assert C.new<=72*C.g-124
        mp=C.P  # linear image, det>0
        for T in TT[:3]+TT[-1:]: full(C.P,C.Z,C.G,C.S,T)
        assert len({frozenset(map(frozenset,T)) for T in TT})==len(set(map(frozenset,ch)))
        out+=('points',C.new+C.g,'ratio new/g',round(C.new/C.g,1),C.stats)
    print(*out,flush=True)
t0=time.time()
run(5,0,allc=True);run(6,0,allc=True);run(8,0,allc=True);run(5,0,M=3,allc=True)
for m in(7,9,10): run(m,4)
for m in(3,4,5,6,8,9): run(m,0,rule=2)
run(13,8,close=False); run(12,2)
print(time.time()-t0)
