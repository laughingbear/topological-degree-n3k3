# reader's own program for Theorem A; exact integers
import sys
from itertools import combinations
from collections import defaultdict,Counter
def build(m):
    N=2*m+1
    a=lambda i:('a',i); b=lambda j:('b',j); c=lambda k:('c',k); o=('o',0)
    st=defaultdict(list)
    for i in range(1,2*m+1):
        for j in range(1,2*m+1):
            st[(i+j)//4].append(frozenset([a(i),a(i+1),b(j),b(j+1)]))
    assert sorted(st)==list(range(m+1))
    def bd(T):
        C=Counter(t-{v} for t in T for v in t); assert max(C.values())<=2
        return [t for t,n in C.items() if n==1]
    K0=set()
    for k in st:
        for t in bd(st[k]): K0.add(t|{c(k)})
    for t in bd([t for k in st for t in st[k]]): K0.add(t|{o})
    K=set(K0); tk=[]
    for k in range(m):
        t=frozenset([a(1),a(2),b(4*k+3)]) if 4*k+4<=2*m else frozenset([a(4*k+4-2*m),b(2*m),b(2*m+1)])
        tk.append(t)
        for x in (c(k),c(k+1)): K.remove(t|{x})
        for v in t: K.add((t-{v})|{c(k),c(k+1)})
    return N,K0,K,tk
def faces(K):
    F=set()
    for t in K:
        for r in range(1,5):
            for s in combinations(sorted(t),r): F.add(frozenset(s))
    return F
def comps(V,edges):
    p={v:v for v in V}
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    n=len(p)
    for e in edges:
        x,y=f(e[0]),f(e[1])
        if x!=y: p[x]=y; n-=1
    return n
def rank2(rows):
    piv={}
    for r in rows:
        while r:
            h=r.bit_length()
            if h in piv: r^=piv[h]
            else: piv[h]=r; break
    return len(piv)
def acyc(S):  # S set of nonempty simplices, closed; mod 2 homology of a point
    S=set(S)
    if not S: return False
    by=defaultdict(list)
    for s in S: by[len(s)].append(s)
    D=max(by); rk={1:0,D+1:0}
    for d in range(2,D+1):
        ix={s:i for i,s in enumerate(by[d-1])}
        rk[d]=rank2([sum(1<<ix[s-{v}] for v in s) for s in by[d]])
    return all(len(by[d])-rk[d]-rk[d+1]==(1 if d==1 else 0) for d in range(1,D+1))
class Cx:
    def __init__(s,K):
        s.K=K; s.F=faces(K); s.V=sorted({v for t in K for v in t}); s.E=[tuple(e) for e in s.F if len(e)==2]
        s.chi=[(f,-(-1)**len(f)) for f in s.F]; s.at=defaultdict(list)
        for f in s.F:
            for v in f: s.at[v].append(f)
        s.memo={}
    def good(s,W):   # inside a 3-sphere: chi=1, W connected, complement connected (duality)
        W=frozenset(W)
        if W in s.memo: return s.memo[W]
        U=set(s.V)-W
        r=bool(W) and bool(U) and sum(x for f,x in s.chi if f<=W)==1 and comps(W,[e for e in s.E if e[0] in W and e[1] in W])==1 and comps(U,[e for e in s.E if e[0] in U and e[1] in U])==1
        s.memo[W]=r; return r
    def ind(s,W): return [f for f in s.F if f<=W]
    def link(s,v,W): return {f-{v} for f in s.at[v] if len(f)>1 and f-{v}<=W}
def cycle(S):
    d=defaultdict(set)
    for f in S:
        if len(f)==2:
            x,y=f; d[x].add(y); d[y].add(x)
    return all(len(x)==2 for x in d.values()) and comps(d,[tuple(f) for f in S if len(f)==2])==1
def sph(X):
    assert set(Counter(t-{v} for t in X.K for v in t).values())=={2}
    for e in X.F:
        if len(e)==2: assert cycle({f-e for f in X.F if e<f})
    for v in X.V:
        L=X.link(v,set(X.V)); assert sum(-(-1)**len(f) for f in L)==2 and comps({x for f in L for x in f},[tuple(f) for f in L if len(f)==2])==1
def split3(vec,V):
    # all splits of a general position rank 3 system
    n=len(V); out=set()
    for x in range(n):
        for y in range(x+1,n):
            p,q=vec[V[x]],vec[V[y]]
            w=(p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0])
            P=[]
            for z in range(n):
                if z in(x,y): continue
                r=vec[V[z]]; d=sum(w[t]*r[t] for t in range(3)); assert d!=0
                if d>0: P.append(V[z])
            for e in ((),(V[x],),(V[y],),(V[x],V[y])):
                W=frozenset(P+list(e)); out.add(W); out.add(frozenset(V)-W)
    return {W for W in out if W and len(W)<n}
def run(m):
    N,K0,K,tk=build(m); X0,X=Cx(K0),Cx(K); sph(X0); sph(X)
    V=X.V; n=len(V); assert n==5*m+4 and len(K)-len(K0)==m
    A=[v for v in V if v[0]=='a'];B=[v for v in V if v[0]=='b'];C=[v for v in V if v[0]=='c'];o=('o',0)
    for i in range(1,N+1):
        for j in range(1,N+1):
            e=frozenset([('a',i),('b',j)]); assert (e in X0.F)==(i in(1,N) or j in(1,N) or (i+j)%4<2)
        for k in range(m+1):
            see=(i-3<=4*k<=i+2*m) if i<N else N-3<=4*k
            for g in 'ab':
                assert (frozenset([(g,i),('c',k)]) in X0.F)==see
                if i<N: assert (frozenset([(g,i),(g,i+1),('c',k)]) in X0.F)==((frozenset([(g,i),('c',k)]) in X0.F) and (frozenset([(g,i+1),('c',k)]) in X0.F))
    assert {f for f in X0.F-X.F if len(f)<4}==set(tk)
    T=[frozenset([('a',i),('b',j),('c',(i+j)//4)]) for i in range(1,2*m+1) for j in range(1,2*m+1) if (i+j)%4==0]
    assert all(t in X.F for t in T) and len(T)==m*m and max(Counter(t-{v} for t in T for v in t).values())==1
    # (1) pencil, every subset C_I
    full=set(V)
    ps=[set(A)|set(I) for r in range(m+2) for I in combinations(C,r)]+[set(B)|set(I) for r in range(m+2) for I in combinations(C,r)]
    ps+=[set(C)|{v for v in A if v[1]<=i} for i in range(N+1)]+[set(C)|{v for v in B if v[1]>=j} for j in range(1,N+2)]+[set(C)|set(B),set(C)|set(B)|{o}]
    assert all(X.good(W) for W in ps)
    # (2) bent system with two values of e
    cnt=[]
    for D in (10**8,10**11):
        vec={('o',0):(D*D,1,0)}   # (1,e^2,0) scaled
        for v in A: vec[v]=(v[1]*D,D-v[1]**2,D)
        for v in B: vec[v]=(v[1]*D,-D+v[1]**2,D)
        for v in C: vec[v]=((8*v[1]+3)*D,4*v[1]**2,4*D)
        S=split3(vec,V); cnt.append(len(S)); assert len(S)==n*(n-1) and all(X.good(W) for W in S)
        last=S if len(cnt)==1 else last
        assert last==S and frozenset(A) in S
    if m<=3:
        for W in S: assert acyc(X.ind(W))
    # claim for K0[W(p,q)], and the order of steps (a)-(f)
    seen=set(); st=Counter(); zero=0
    for p2 in range(-2*(6*m+8),2*(6*m+8)):
        for q2 in range(-2*(6*m+8),2*(6*m+8)):
            # p=p2/2,q=q2/2 , c: 4k+3/2<p+q ; add offset 1/8 variants through 3 choices
            for off in (0,1,-1):
                P=4*p2+off;Q=4*q2       # units 1/8
                W=frozenset([v for v in A if 8*v[1]<P]+[v for v in B if 8*v[1]<Q]+[v for v in C if 32*v[1]+12<P+Q])
                if not W or W in seen: continue
                seen.add(W); assert X0.good(W) and X.good(W)
                for k in range(m):
                    I=W&(tk[k]|{('c',k),('c',k+1)}); assert I!=tk[k] and I!={('c',k),('c',k+1)}
                order(X0,m,N,set(W),st)
                if W=={('c',0)}: zero=1
    # (3)
    gr={v:('B' if v[0]=='o' else v[0].upper()) for v in V}
    abc=[f for f in X.F if len(f)==3 and len({gr[v] for v in f})==3]
    ed=[]
    for t in X.K:
        L=[t-{v} for v in t if t-{v} in set() or len({gr[u] for u in t-{v}})==3]
        if L: assert len(L)==2; ed.append(tuple(L))
    assert len(ed)==len(abc) and comps(abc,ed)==1 and all(x==2 for x in Counter(z for e in ed for z in e).values())
    assert all(X.good({v for v in V if gr[v]==g}) for g in 'ABC') and set(T)<=set(abc)
    print('m',m,'V',n,'|T|',len(T),'splits',cnt,'W(p,q)',len(seen),'W={c0} occurs',zero,'abc cycle',len(abc),'steps',dict(st),flush=True)
def order(X,m,N,W,st):
    a=lambda i:('a',i); b=lambda i:('b',i); c=lambda k:('c',k)
    def take(v,s):
        assert v in W; W.remove(v); L=X.link(v,W); assert acyc(L),(v,s,sorted(W)); st[s]+=1
    i=sum(v[0]=='a' for v in W); j=sum(v[0]=='b' for v in W); cs=lambda:[v[1] for v in W if v[0]=='c']
    if i==0 or j==0:
        if i==j==0: assert W=={c(0)}; st['i=j=0']+=1; return
        for k in cs(): take(c(k),'a')
        return
    if i==N or j==N:
        for k in cs():
            if 4*k>=i+j: take(c(k),'b')
    for k in cs():
        assert 4*k<=i+j
        if 4*k==i+j: assert i<N and j<N; take(c(k),'c')
    def d(i,j):
        for k in cs():
            if 4*k+1==i+j: take(c(k),'d')
        assert sorted(cs())==[k for k in range(m+1) if 4*k+2<=i+j]
    d(i,j)
    def sub(L,vs,tag):   # take b's out of the link L in the author's order, then test the cone
        L=set(L)
        for v in vs:
            l={f-{v} for f in L if v in f and len(f)>1}; assert acyc(l),(tag,v); L={f for f in L if v not in f}; st[tag]+=1
        return L
    for (x,y) in (('a','b'),('b','a')):
        while True:
            i=sum(v[0]==x for v in W); j=sum(v[0]==y for v in W)
            if i==1: break
            L=X.link((x,i),W-{(x,i)})
            if i<N: L=sub(L,[(y,u) for u in range(1,j+1) if (i+u)%4==0 and u<=2*m],'e:b out')
            else: L=sub(L,[(y,u) for u in range(j,0,-1)],'e:i=N b out')
            for f in L: assert f|{(x,i-1)} in L or f=={(x,i-1)},('cone',i,j)
            take((x,i),'e' if i<N else 'e:i=N')
            d(i-1,j)
    assert W=={a(1),b(1),c(0)} and X.ind(frozenset(W)); st['end']+=1
for m in map(int,sys.argv[1:]): run(m)
