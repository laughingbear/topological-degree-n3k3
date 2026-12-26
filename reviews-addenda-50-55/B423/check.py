# B423 own program. Exact integers for all combinatorial/sign claims; float only for Lemma 4 angles / Lemma A.
import random,itertools,math,sys
from collections import defaultdict
import numpy as np
from scipy.spatial import ConvexHull
rnd=random.Random(423)
def det(M):
    M=[r[:] for r in M];n=len(M);s=1;p=1   # Bareiss
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else:return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def coef(X,T,h):   # signs of c_i (Cramer), exact
    B=[X[v] for v in T];d=sg(det(B));out=[]
    for i in range(4):
        C=B[:];C[i]=h;out.append(d*sg(det(C)))
    return out
def hull(X):
    H=ConvexHull(np.array(X,float));Ts=[tuple(sorted(map(int,s))) for s in H.simplices]
    if len(H.vertices)!=len(X):return None
    for T in Ts:   # exact check: supporting, simplicial, O inside
        p=X[T[0]];B=[[a-b for a,b in zip(X[v],p)] for v in T[1:]]
        ss={sg(det(B+[[a-b for a,b in zip(X[v],p)]])) for v in range(len(X)) if v not in T}
        so=sg(det(B+[[-b for b in p]]))
        if len(ss)!=1 or 0 in ss or so not in ss:return None
    return set(Ts)
def tris(Ts):
    t=defaultdict(list)
    for T in Ts:
        for i in range(4): t[T[:i]+T[i+1:]].append(T)
    return t
def degs(Ts):
    d=defaultdict(int)
    for T in Ts:
        for e in itertools.combinations(T,2): d[e]+=1
    return d
PAIR=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
def comb(Ts,V,st):
    t=tris(Ts);d=degs(Ts);F=len(Ts)
    assert all(len(x)==2 for x in t.values()) and len(d)==V+F
    for D in range(3,16):
        TD=sum(all(d[e]<D for e in itertools.combinations(x,2)) for x in t)
        HD=sum(v>=D for v in d.values())
        ND=sum(not any(d[(T[a],T[b])]>=D and d[(T[c],T[e])]>=D for (a,b),(c,e) in PAIR) for T in Ts)
        assert TD<=2*ND and ND<=2*TD+4*HD and HD*D<=6*F
        X3=sum(all(d[e]>=D for e in itertools.combinations(x,2)) for x in t);assert X3<=2*HD
        for _ in range(2):
            r={T:rnd.choice(PAIR) for T in Ts}
            assert TD<=sum(d[(T[a],T[b])]<D for T in Ts for a,b in r[T])
        for D2 in (D+2,D+6):   # my L13-free bound
            T2=sum(all(d[e]<D2 for e in itertools.combinations(x,2)) for x in t)
            assert ND*D2<=2*T2*D2+24*F
        st['maxND-2TD over HD']=max(st.get('maxND-2TD over HD',0),(ND-2*TD)/HD if HD else 0)
        st['TD/ND']=max(st.get('TD/ND',0),TD/ND if ND else 0)
        st['comb']=st.get('comb',0)+1
def lines(Ts,t,rule):
    nxt=defaultdict(list)
    for T in Ts:
        for p in rule[T]:   # place: in opp i, out opp j, {i,j}=p
            a,b=[T[:i]+T[i+1:] for i in p];nxt[a].append((T,p,b));nxt[b].append((T,p,a))
    seen=set();L=[]
    for s in t:
        if s in seen:continue
        cur=s;prev=None;l=[]
        while True:
            seen.add(cur);T,p,n=[x for x in nxt[cur] if x[0]!=prev][0]
            l.append((T,p));prev=T;cur=n
            if cur==s:break
        L.append(l)
    return L
def geo(X,Ts,st,convex,nh,key):
    V=len(X);F=len(Ts);t=tris(Ts);cyc=0;rules=[{T:rnd.choice(PAIR) for T in Ts} for _ in range(2)]
    Ls=[lines(Ts,t,r) for r in rules]
    for L in Ls: assert sum(map(len,L))==2*F
    for q in range(nh):
        h=[rnd.randint(-10**6,10**6) for _ in range(4)]
        if q%2: h=[rnd.choice((-1,1))*int(10**rnd.uniform(0,6)) for _ in range(4)]
        c={T:coef(X,T,h) for T in Ts}
        if any(0 in x for x in c.values()):continue
        k=[0]*5
        for x in c.values():k[x.count(-1)]+=1
        assert k==[1,V-4,F-2*V+6,V-4,1],(k,V,F)
        G=defaultdict(list);ind=defaultdict(int)
        for tr,(A,B) in t.items():
            a=c[A][[i for i in range(4) if A[i] not in tr][0]];b=c[B][[i for i in range(4) if B[i] not in tr][0]]
            assert a==-b
            if a<0:G[A].append(B);ind[B]+=1
            else:G[B].append(A);ind[A]+=1
        S=[T for T in Ts if ind[T]==0];n=0
        while S:
            T=S.pop();n+=1
            for U in G[T]:
                ind[U]-=1
                if ind[U]==0:S.append(U)
        if n<F:cyc+=1;assert not convex
        for r,L in zip(rules,Ls):
            R=sum(c[T].count(-1)==2 and any(c[T][a]==c[T][b]==-1 for a,b in r[T]) for T in Ts)
            tb=[sum(c[T][p[0]]==c[T][p[1]] for T,p in l) for l in L]
            assert sum(tb)==2*V-4+2*R and all(x%2==0 for x in tb)
            if convex: assert min(tb)>=2 and len(L)<=V-2+R
        st['dirs '+key]=st.get('dirs '+key,0)+1
    st['cyc '+key]=st.get('cyc '+key,0)+cyc
    return cyc
def flip(X,Ts,steps):
    Ts=set(Ts);done=0
    for _ in range(steps):
        t=tris(Ts);tr=rnd.choice(sorted(t));A,B=t[tr]
        d=[v for v in A if v not in tr][0];e=[v for v in B if v not in tr][0]
        # c of e in basis (tr,d): coefficient of d negative. signs on tr:
        T=tr+(d,);s=coef(X,T,X[e])
        if 0 in s:continue
        de=tuple(sorted((d,e)));deg=degs(Ts)
        if s[:3]==[1,1,1]:
            if deg.get(de):continue
            new={tuple(sorted(de+p)) for p in itertools.combinations(tr,2)};old={A,B}
        elif s[:3].count(-1)==1:   # edge pq of tr, third r negative : pq|... circuit {d,e,r}|{p,q}: 3-2
            r=tr[s.index(-1)];pq=tuple(v for v in tr if v!=r)
            old={tuple(sorted(pq+x)) for x in ((d,e),(d,r),(e,r))}
            if not old<=Ts or tuple(sorted((d,e,r))) in t:continue
            if deg[pq]!=3:continue
            new={tuple(sorted((d,e,r,v))) for v in pq}
        else:continue
        Ts=(Ts-old)|new;done+=1
    return Ts,done
def angles(X,T):
    U=np.linalg.inv(np.array([X[v] for v in T],float)).T;U/=np.linalg.norm(U,axis=1)[:,None]
    return U
if __name__=="__main__":
    st={}
    def rp(V,kind):
        while 1:
            if kind=='sph':
                X=[]
                for _ in range(V):
                    g=[rnd.gauss(0,1) for _ in range(4)];n=math.sqrt(sum(x*x for x in g));X.append([round(3000*x/n) for x in g])
            else:
                X=[]
                for i in range(V):
                    a=2*math.pi*(i+rnd.random()*.3)/V;X.append([round(9000*f(j*a)) for j in(1,2) for f in(math.cos,math.sin)])
            H=hull(X)
            if H:return X,H
    ex=[]
    for V in (6,7,8,10,12,16,20,26):
        for kind in('sph','cyc'):
            for _ in range(3):
                X,H=rp(V,kind);comb(H,V,st);geo(X,H,st,True,12,'convex')
                Y,n=flip(X,H,40*V);comb(Y,V,st);c=geo(X,Y,st,False,30,'flipped');st['flips']=st.get('flips',0)+n
                if c:ex.append((V,kind,len(Y),c))
    print(st);print('flipped fans with upward cycle',ex)
    # Lemma 4 float
    for V,kind in((12,'sph'),(14,'cyc')):
        X,H=rp(V,kind);Y,_=flip(X,H,400)
        for nm,Q in(('convex',H),('flipped',Y)):
            hs=np.random.default_rng(1).normal(size=(200000,4));L=0;R=0;MU=0
            for T in Q:
                U=angles(X,T);s=hs@U.T>0;p=rnd.choice(PAIR);k=s.sum(1);MU+=(k!=2).mean()
                for a,b in p:L+=math.pi-math.acos(U[a]@U[b])
                a,b=p[0];R+=((k==2)&(s[:,a]==s[:,b])).mean()
            print('Lemma4',V,kind,nm,L/(2*math.pi),V-2+R,'sum mu',MU,2*V-6)
    # n-gon joins and cyclic: long edges flat
    n=20;J=[tuple(sorted((i,(i+1)%n)))+tuple(sorted((n+j,n+(j+1)%n))) for i in range(n) for j in range(n)]
    comb(set(J),2*n,st);print('join lines',len(lines(J,tris(J),{T:PAIR[0] for T in J})))
    N=40;C=[];ru={}
    for i in range(N):
        for j in range(i+2,N):
            if (j+1)%N==i:continue
            T=tuple(sorted({i,i+1,j,(j+1)%N}));C.append(T)
            e=tuple(sorted(T.index(x) for x in(i,i+1)));f=tuple(sorted(T.index(x) for x in(j,(j+1)%N)))
            ru[T]=(e,f)
    print('cyclic',len(C),len(set(C)));comb(set(C),N,st);L=lines(C,tris(C),ru);print('cyclic lines',len(L),[len(set(map(str,l))) for l in L],'triangles',len(tris(C)))
