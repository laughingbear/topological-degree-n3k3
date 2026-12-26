# B562: exact checks (integers) of Addendum 50 section 2, Addendum 51 section 12.1, Addendum 55 section 6 (level) on small random shapes
import random,itertools,sys
def det(M):
    n=len(M)
    M=[r[:] for r in M]; s=1; prev=1   # Bareiss
    for k in range(n-1):
        if M[k][k]==0:
            p=next((r for r in range(k+1,n) if M[r][k]!=0),None)
            if p is None: return 0
            M[k],M[p]=M[p],M[k]; s=-s
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[n-1][n-1]
sg=lambda x:(x>0)-(x<0)
class Shape:
    def __init__(s,P):  # P dict name->4 ints
        s.P=P; s.N=sorted(P)
        s.o={}  # orientation signs of 5-sets
        for q in itertools.combinations(s.N,5):
            x=sg(det([[1]+list(P[i]) for i in q])); assert x; s.o[q]=x
    def chi(s,t,x):  # sign of det(t sorted..., x)
        t=list(t); k=sum(1 for a in t if a<x); q=tuple(t[:k]+[x]+t[k:]); return s.o[q]*(-1)**(4-k)
    def hull(s,N):
        F={}
        for t in itertools.combinations(N,4):
            r={s.chi(t,x) for x in N if x not in t}
            if len(r)==1: F[t]=r.pop()
        return F
def edges(F): return {e for t in F for e in itertools.combinations(t,2)}
def degree(F,C,u):
    d=0
    for t,o in F.items():
        D=det([C[i] for i in t]); assert D
        ok=all(sg(det([C[j] if j!=i else u for j in t]))==sg(D) for i in t)
        if ok: d+=o*sg(D)
    return d
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
n=0; stat={'few':0,'maxdrop':0,'lev':0}
while n<250:
    V=rnd.randint(6,9)
    kind=rnd.random()
    if kind<.5:
        P={i:[rnd.randint(-60,60) for _ in range(4)] for i in range(V)}
    else:  # near the moment curve: few or no missing pairs
        ts=rnd.sample(range(-9,10),V); P={i:[t*9+rnd.randint(-3,3),t*t*3+rnd.randint(-6,6),t**3+rnd.randint(-9,9),t**4//3+rnd.randint(-9,9)] for i,t in enumerate(ts)}
    try: S=Shape(P)
    except AssertionError: continue
    K=S.hull(S.N)
    if len({i for t in K for i in t})<V: continue
    C={i:[rnd.randint(-50,50) for _ in range(4)] for i in range(V)}
    u=[rnd.randint(-999,999) for _ in range(4)]
    try:
        d=degree(K,C,u)
        E=edges(K); F=len(K); M=V*(V-1)//2-len(E); assert F==len(E)-V
        q1=sum(1 for t,o in K.items()); I=0
        for v in S.N:
            R=[x for x in S.N if x!=v]; Q=S.hull(R); EQ=edges(Q)
            iv=len(EQ-E); I+=iv; mv=sum(v in e for e in E)
            Nv=[t for t in Q if t not in K]; assert len(Nv)==mv-3+iv<=V-4+iv
            assert all(e in EQ for e in E if v not in e)
            for t in K:
                if v not in t: assert Q[t]==K[t]
            assert abs(d-degree(Q,C,u))<=len(Nv)
        assert I<=(3 if V>=7 else 4)*M
        assert 12*abs(d)<=2*V*V-7*V-(M if V>=7 else 0)
        # 12.1: take away corners one after the other until all edges are present: sum of i_v <= M
        N=S.N[:]; H=K; s=0; b=0; d0=d; t=0
        while True:
            Eh=edges(H); mis=[e for e in itertools.combinations(N,2) if e not in Eh]
            if not mis or len(N)==5: break
            v=max(N,key=lambda x:sum(x in e for e in mis)); mv=sum(v in e for e in Eh)
            N2=[x for x in N if x!=v]; H2=S.hull(N2); iv=len(edges(H2)-Eh); s+=iv; b+=mv-3+iv; t+=1; N,H=N2,H2
        d1=degree(H,C,u); assert s<=M and abs(d-d1)<=b<=t*(V-4)+M; stat['maxdrop']=max(stat['maxdrop'],abs(d-d1)); stat['few']+=t>0
    except AssertionError as e:
        if any(det([C[i] for i in t])==0 for t in itertools.combinations(S.N,4)): continue
        raise
    n+=1
print(n,'shapes ok',stat)
# level of the link five of an edge of degree 5, all edges present, V = 8..11
m=0; vals={}
tries=0
while m<120 and tries<4000:
    tries+=1
    V=rnd.randint(8,11); ts=rnd.sample(range(-14,15),V)
    P={i:[t*20+rnd.randint(-9,9),t*t*6+rnd.randint(-14,14),t**3+rnd.randint(-22,22),t**4//6+rnd.randint(-30,30)] for i,t in enumerate(ts)}
    try: S=Shape(P)
    except AssertionError: continue
    K=S.hull(S.N); E=edges(K)
    if len(E)<V*(V-1)//2: continue
    for v,u in E:
        T=[t for t in K if v in t and u in t]
        if len(T)!=5: continue
        L=sorted({x for t in T for x in t}-{u,v})
        lev=min(sum(S.chi(tuple(x for x in L if x!=i),y)==S.chi(tuple(x for x in L if x!=i),i) for y in S.N if y==i or y not in L) for i in L)
        # ring order and naming: D_v(u)={123,134,145}
        def fan(a,b):
            Q=S.hull([x for x in S.N if x!=a]); return {tuple(sorted(set(t)-{b})) for t in Q if b in t and t not in K}
        nb={x:[y for t in T for y in t if x in t and y not in (x,u,v)] for x in L}
        Dv,Du=fan(v,u),fan(u,v); found=0
        for a,b in ((Dv,Du),(Du,Dv)):
            for s in L:
                for w in nb[s]:
                    r=[s,w]
                    while len(r)<5: r.append(next(y for y in nb[r[-1]] if y!=r[-2]))
                    f=lambda *z:tuple(sorted(r[i-1] for i in z))
                    if a=={f(1,2,3),f(1,3,4),f(1,4,5)} and b=={f(2,3,4),f(2,4,5),f(1,2,5)}: found=1; R=r
        assert found
        cnt={(1,2):0,(1,4):0,(2,4):0}
        for z in S.N:
            if z in L or z in (u,v): continue
            side=tuple(i for i in range(1,6) if S.chi(tuple(sorted(x for x in R if x!=R[i-1])),z)!=S.chi(tuple(sorted(x for x in R if x!=R[i-1])),R[i-1]))
            # i on other side than z  <=> i and z in the same group
            assert side in cnt,(side); cnt[side]+=1
        pred=3+min(cnt.values())
        if V>=9: assert lev==pred,(V,lev,pred,cnt)
        vals[(V,lev,pred)]=vals.get((V,lev,pred),0)+1; m+=1
print('degree-5 edges',m,vals)
