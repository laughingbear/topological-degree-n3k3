from lib import *
random.seed(int(sys.argv[1])); from collections import defaultdict
import time
cnt=defaultdict(int); rat={}; Iratio={}
n=5
def shape(kind):
    V=random.randint(6,11)
    if kind=='random': return [rvec(5) for _ in range(V)]
    if kind=='cyclic':
        ts=random.sample(range(-12,13),V); return [[t**k for k in range(1,6)] for t in sorted(ts)]
    if kind=='missing': # iterated: new point just beyond a random face
        P=[rvec(5,1000) for _ in range(6)]
        while len(P)<V:
            K=hull(P)
            if K is None: return P
            f=random.choice(K); k=random.randint(1,5); f=random.sample(f,k)
            c=[Fr(sum(p[i] for p in P),len(P)) for i in range(5)]
            m=[Fr(sum(P[a][i] for a in f),k) for i in range(5)]
            e=Fr(1,random.choice([20,50,200]))
            P.append([int(1000*(m[i]+e*(m[i]-c[i])+Fr(random.randint(-9,9),1000)))for i in range(5)] )
            P=[p if j==len(P)-1 else [1000*x for x in p] for j,p in enumerate(P)]
        return P
    if kind=='join': # near direct sums: circles/segments in complementary planes + tiny perturbation
        P=[];S=10**5
        import math
        a=random.randint(3,6); b=random.randint(3,5)
        for i in range(a): P.append([int(S*math.cos(6.283185*i/a)),int(S*math.sin(6.283185*i/a)),0,0,0])
        for i in range(b): P.append([0,0,int(S*math.cos(6.283185*i/b)),int(S*math.sin(6.283185*i/b)),0])
        P+=[[0,0,0,0,S],[0,0,0,0,-S]]
        return [[x+random.randint(-50,50) for x in p] for p in P]
def run(P,C,kind):
    V=len(P); K=hull(P)
    if K is None: return
    assert closed_oriented(K)
    def ana(K,u):
        r=[(f,)+coords([C[v] for v in f],u) for f in K]
        return None if any(D==0 or 0 in c for _,D,c in r) else r
    u=rvec(5); r=ana(K,u)
    if r is None:return
    S=[0]*6
    for f,D,c in r:S[c.count(1)]+=D
    if S[5]<0:
        P=[[-p[0]]+p[1:] for p in P]; return run(P,C,kind)
    d,x,y=S[5],S[4],S[3]; F=len(K); p=sum(D>0 for _,D,_ in r); q=F-p
    fv=fvec(K,5); E,G=fv[1],fv[2]; M=V*(V-1)//2-E
    assert F==2*E-6*V+12 and G==2*F+2*V-4 and 2*(d+x+y)==p-q
    assert 2*(6*d+2*x)<=2*(3*p+2*q)-G                     # (W)
    # w_e for e with 1,2,3 corners
    w=defaultdict(int)
    for f,D,c in r:
        for j in(1,2,3):
            for e in itertools.combinations(range(5),j):
                if all(c[a]>0 for a in range(5) if a not in e): w[frozenset(f[a] for a in e)]+=D
    Ks={frozenset(f) for f in K}; sK={frozenset(f):D for f,D,_ in r}
    faces={frozenset(e) for f in K for j in(1,2,3) for e in itertools.combinations(f,j)}
    edges={e for e in faces if len(e)==2}
    na=[0]*6; I=0; perEdge=defaultdict(int)
    for v in range(V):
        Q=hull(P,[i for i in range(V) if i!=v]); assert Q is not None
        Qs={frozenset(f) for f in Q}
        assert all(f in Qs for f in Ks if v not in f)
        Nv=[f for f in Q if frozenset(f) not in Ks]
        eQ={frozenset(e) for f in Q for e in itertools.combinations(f,2)}
        assert all(e in eQ for e in edges if v not in e)
        iv=eQ-edges; I+=len(iv)
        for e in iv: perEdge[e]+=1
        Fv=sum(v in f for f in Ks); mv=sum(v in e for e in edges)
        assert len(Nv)==Fv-2*mv+2*len(iv)+6
        walls=defaultdict(list); cs=defaultdict(int)
        for T in Nv:
            s=[]
            for i in range(5):
                xw=T[:i]+T[i+1:]; z=sg((-1)**i*det([C[v]]+[C[a] for a in xw])); s.append(z)
                walls[frozenset(xw)].append(z)
            assert 0 not in s; na[s.count(1)]+=1
            for j in(0,1,2):
                for g in itertools.combinations(range(5),j):
                    z={s[i] for i in range(5) if i not in g}
                    if len(z)==1: cs[frozenset(T[a] for a in g)]+=z.pop()
                    else: cs[frozenset(T[a] for a in g)]+=0
        for X,z in walls.items():
            if X|{v} in Ks: assert len(z)==1 and z[0]==sK[X|{v}]
            else: assert len(z)==2 and sum(z)==0
        assert {X|{v} for X in walls if len(walls[X])==1}=={f for f in Ks if v in f}
        for g,c in cs.items():                              # Lemma 2, every g
            assert c==(w[g|{v}] if (g|{v}) in faces else 0)
        cnt['lemma2 cases']+=len(cs)
        for e in faces:
            if v in e: assert (e-{v}) in cs or w[e]==0
    N=sum(na)
    assert N==5*F-4*E+2*I+6*V and I<=5*M and (not perEdge or max(perEdge.values())<=5)
    assert na[5]-na[0]==5*d+x and na[4]-na[1]==-7*d+x+(p-q) and na[3]-na[2]==-4*d-8*x+2*(p-q)
    assert 8*d-8*x+(p-q)<=N and 32*d<=20*E+2*I-70*V+152<=10*V*(V-1)-70*V+152 and 16*d<=5*V*V-40*V+76
    cnt[kind]+=1
    if M and I: Iratio[kind]=max(Iratio.get(kind,0),I/M)
    k=(kind,V); rat[k]=max(rat.get(k,(0,)),(d,(5*V*V-40*V+76)//16))
def climb(K,V,it):
    u=rvec(5); C=[rvec(5) for _ in range(V)]
    f=lambda C:abs(sum(D for D,c in (coords([C[v] for v in t],u) for t in K) if min(c)>0))
    c=f(C)
    for _ in range(it):
        D=list(C); D[random.randrange(V)]=rvec(5); x=f(D)
        if x>=c:C,c=D,x
    return C
t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    for kind in('random','cyclic','missing','join'):
        P=shape(kind); K=None
        if len(P)>=7: 
            K=hull(P)
            if K is None: cnt['rejected '+kind]+=1; continue
            C=[rvec(5) for _ in P] if random.random()<.5 else climb(K,len(P),60)
            run(P,C,kind)
print(dict(cnt)); print('I/M max',Iratio); print('best d / bound',dict(sorted(rat.items())))
