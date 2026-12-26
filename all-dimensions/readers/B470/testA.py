from lib import *
random.seed(int(sys.argv[1])); from collections import defaultdict
def flips(n,steps):       # random triangulated sphere by bistellar flips (not nec. convex), oriented
    K={frozenset(range(n+1))-{i} for i in range(n+1)}; nv=n+1
    for _ in range(steps):
        t=random.choice(sorted(map(sorted,K))); k=random.randint(1,n)
        if k==n and nv<n+(6 if n<6 else 4):
            K.remove(frozenset(t)); K|={frozenset(t)-{x}|{nv} for x in t}; nv+=1; continue
        A=frozenset(random.sample(t,k)); st=[f for f in K if A<=f]
        L=set().union(*st)-A
        if len(st)==n+1-k and len(L)==n+1-k and not any(L<=f for f in K):
            for f in st:K.remove(f)
            K|={(A|L)-{x} for x in A}
    # orient
    K=[tuple(sorted(f)) for f in K]; o={K[0]:1}; r=defaultdict(list)
    for f in K:
        for i in range(n): r[f[:i]+f[i+1:]].append((f,(-1)**i))
    st=[K[0]]
    while st:
        f=st.pop()
        for i in range(n):
            for g,s in r[f[:i]+f[i+1:]]:
                if g!=f and g not in o: o[g]=-o[f]*(-1)**i*s; st.append(g)
    K=[f if o[f]>0 else (f[1],f[0])+f[2:] for f in K]
    assert closed_oriented(K); return K
cnt=defaultdict(int); best={}
def check(K,C,n,kind):
    r=n//2; mu=Fr(r*(r-1),2) if n%2==0 else Fr(r*r,2); B={3:Fr(1),4:Fr(2)}.get(n,Fr((n-1)*(n-2),4))
    F=len(K); ps=[]
    res=[]
    for rep in range(2):
        u=rvec(n); dat=[]
        for f in K:
            D,c=coords([C[v] for v in f],u)
            if D==0 or 0 in c: return None
            dat.append((f,D,c))
        S=[0]*(n+1)
        for f,D,c in dat:S[c.count(1)]+=D
        w=[defaultdict(int) for _ in range(n+1)]
        pe=defaultdict(int)
        for f,D,c in dat:
            for i in range(n+1):
                for out in itertools.combinations(range(n),i):
                    e=frozenset(f)-{f[a] for a in out}
                    w[i][e]+= D if all(c[a]>0 for a in out) else 0
            for e in itertools.combinations(f,n-2): pe[frozenset(e)]+=D>0
        for i in range(n+1): assert sum(w[i].values())==sum(S[m]*comb(m,i) for m in range(n+1))
        res.append((S,[dict(x) for x in w]))
    assert res[0]==res[1]             # independence of u
    S=res[0][0]; assert S==S[::-1]; d=S[n]
    if d<0: 
        return check([(f[1],f[0])+f[2:] for f in K],C,n,kind)
    p=sum(D>0 for _,D,_ in dat); q=F-p; assert sum(S)==p-q
    for e,x in res[0][1][2].items(): assert 2*x<=pe[e]-1
    G=len(pe); A=Fr(n*(n-1),4)-mu; g1=Fr((n-1)*(n-2),4)
    assert 2*A*d<=A*p+g1*q-Fr(G,2) and 2*d<=p and G>=mu*F
    assert d<=Fr(F,2)-G/(4*B)<=Fr(F,2)*(1-mu/(2*B))
    if n==5:
        V=len(set().union(*K)); assert G==2*F+2*V-4 and 6*d<=2*F-V+2<=2*V*V-15*V+26
    cnt[n,kind]+=1
    key=(n,kind); best[key]=max(best.get(key,0),float(d/(Fr(F,2)-G/(4*B)))); return d
def climb(K,C,n,it):
    V=len(C); u=rvec(n)
    f=lambda C:(lambda r:sum(D for D,c in r if min(c)>0))([coords([C[v] for v in t],u) for t in K])
    c=abs(f(C))
    for _ in range(it):
        D=dict(C); D[random.choice(list(C))]=rvec(n); x=abs(f(D))
        if x>=c:C,c=D,x
    return C
import time; t0=time.time(); NS=tuple(map(int,sys.argv[3].split(",")))
while time.time()-t0<float(sys.argv[2]):
    for n in NS:
        for kind in('convex','flips'):
            if kind=='convex':
                V=random.randint(n+1,n+(6 if n<6 else 3)); K=hull([rvec(n) for _ in range(V)])
                if K is None: continue
            else: K=flips(n,60 if n<6 else 25)
            vs=sorted(set().union(*K)); C={v:rvec(n) for v in vs}
            if n<6 and random.random()<.5 : C=climb(K,C,n,60)
            check(K,C,n,kind)
print(dict(cnt)); print('max d/bound',{k:round(v,3) for k,v in best.items()})
