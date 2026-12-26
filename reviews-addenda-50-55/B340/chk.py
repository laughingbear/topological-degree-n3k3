# B340 own exact check of P822, written from the text only. Integers only.
import random,sys,itertools
from collections import defaultdict,Counter
def det(M):
    n=len(M)
    if n==1: return M[0][0]
    if n==2: return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return sum((-1)**i*M[0][i]*det([r[:i]+r[i+1:] for r in M[1:]]) for i in range(n) if M[0][i])
def norm(s):
    s=list(s);sg=1
    for i in range(len(s)):
        for j in range(len(s)-1-i):
            if s[j]>s[j+1]: s[j],s[j+1]=s[j+1],s[j];sg=-sg
    return tuple(s),sg
def add(ch,s,c):
    t,g=norm(s); ch[t]+=g*c
    if ch[t]==0: del ch[t]
def bd(ch):
    r=defaultdict(int)
    for s,c in ch.items():
        for i in range(len(s)): add(r,s[:i]+s[i+1:],c*(-1)**i)
    return r
def cone(a,ch,c0=1,out=None):
    out=defaultdict(int) if out is None else out
    for s,c in ch.items(): add(out,(a,)+s,c*c0)
    return out
def build(m,rule,sw=None,M=1,rng=None):
    q=4*(M+m); co={}
    for j in range(1,m+1):
        co[('B',j)]=[1,-(M+j),0,q**(2*j-1)]; co[('C',j)]=[1,M+j,q**(2*j),0]
    for i in range(-m-3,m+4):
        co[('A',i)]=[0,0,1,q**(2*i)] if i>=0 else [0,0,q**(-2*i),1]
    co[('o',0)]=[-1,0,-q*q,-q]
    free=[]; S=defaultdict(lambda:defaultdict(int)); st={}
    for j in range(1,m):
        for k in range(1,m):
            e=j-k
            if rule==2: i=2*(e//2)
            else:
                i=3*(e//3)
                if e%3==2:
                    if j==1: i=e+1
                    elif 2<=j<=m-2 and 2<=k<=m-2:
                        free.append((j,k))
                        if (j,k) in sw if sw is not None else rng.random()<.5: i=e+1
            st[j,k]=i
            c=(('B',j),('B',j+1),('C',k),('C',k+1))
            assert det([co[v] for v in c])>0
            add(S[i],c,1)
    D=lambda s:det([co[v] for v in s])
    T=defaultdict(int); near={}
    for i,s in S.items():
        a=('A',i); far=defaultdict(int); nr=defaultdict(int)
        for t,c in bd(s).items():
            assert abs(c)==1
            d=D((a,)+t)*c; assert d!=0
            (far if d>0 else nr)[t]=c
        assert far; near[i]=nr
        cone(a,far,1,T)
        # Lemma 2: near only on right (contains C_m, two B's) with e>i, or top (B_m, two C's) with e=i
        exp=set()
        for (j,k),ii in st.items():
            if ii==i:
                if k==m-1 and j-k>i: exp.add((('B',j),('B',j+1),('C',m)))
                if j==m-1 and j-k==i: exp.add((('B',m),('C',k),('C',k+1)))
        assert exp==set(nr),(m,i,exp,set(nr))
    G=bd(T); K=defaultdict(int,T); cone(('o',0),G,-1,K)
    return co,S,st,free,near,G,K
def check(m,rule,sw=None,M=1,rng=None,full=True):
    co,S,st,free,near,G,K=build(m,rule,sw,M,rng)
    assert not bd(K)
    assert all(abs(c)==1 for c in G.values())
    or_={}
    for s,c in K.items():
        assert abs(c)==1 and det([co[v] for v in s])*c>0,(s,)
    F=Counter(f for s in K for f in itertools.combinations(s,3)); assert set(F.values())=={2}
    E=defaultdict(list)
    for s in K:
        for e in itertools.combinations(s,2): E[e].append(tuple(v for v in s if v not in e))
    def circ(L):
        adj=defaultdict(list)
        for a,b in L: adj[a].append(b);adj[b].append(a)
        if any(len(x)!=2 for x in adj.values()): return False
        x0=next(iter(adj));seen={x0};stk=[x0]
        while stk:
            for y in adj[stk.pop()]:
                if y not in seen: seen.add(y);stk.append(y)
        return len(seen)==len(adj)
    assert all(circ(L) for L in E.values())
    V={v for s in K for v in s}
    for v in V: # links: connected, chi=2
        lk=[tuple(u for u in s if u!=v) for s in K if v in s]
        vs={u for t in lk for u in t}; es={e for t in lk for e in itertools.combinations(t,2)}
        assert len(vs)-len(es)+len(lk)==2
        seen={lk[0][0]};ch=True
        while ch:
            ch=False
            for t in lk:
                if seen&set(t) and not set(t)<=seen: seen|=set(t);ch=True
        assert seen==vs
    # covering: rational cone membership by integer linear functionals (cofactors)
    fun=[]
    for s in K:
        A=[co[v] for v in s]; d=det(A); sg=1 if d>0 else -1; rows=[]
        for r in range(4):
            rows.append([sg*(-1)**(r+c)*det([A[x][:c]+A[x][c+1:] for x in range(4) if x!=r]) for c in range(4)])
        fun.append(rows)
    def cov(x):
        n=0
        for rows in fun:
            v=[sum(a*b for a,b in zip(r,x)) for r in rows]
            if min(v)==0: return None
            n+= min(v)>0
        return n
    R=random.Random(5); lst=list(K); smp=lst if full else R.sample(lst,60); cnt=0
    for s in smp:            # a random vector inside every cone (all scales)
        c=[R.randint(1,10**6) for _ in s]
        x=[sum(a*co[v][t] for a,v in zip(c,s)) for t in range(4)]
        n=cov(x); assert n in(1,None),n; cnt+=n==1
    q=4*(M+m)
    for _ in range(300):     # random directions of widely differing scales
        x=[R.choice([-1,1])*R.randint(1,q**R.randint(1,4*m)) for _ in range(4)]
        n=cov(x); assert n in(1,None),n; cnt+=n==1
    return co,K,V,E,F,free,cnt
if __name__=='__main__':
    for M in (1,3):
      for m in range(2,11 if M==1 else 7):
        co,K,V,E,F,free,cnt=check(m,2,M=M,full=m<8)
        mem=[(('A',j-k),('B',j),('C',k)) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%2==0]
        mem=[t for t in mem if t in F]
        ed=Counter(e for t in mem for e in itertools.combinations(t,2))
        assert set(ed.values())=={1}
        print('T1 M',M,'m',m,'f',(len(V),len(E),len(F),len(K)),'members',len(mem),m*m//2,'vectors',cnt,flush=True)
        assert len(V)==3*m and len(mem)==m*m//2
    rng=random.Random(1)
    for m in range(3,12):
        seen={}
        for rep in range(4 if m<9 else 2):
            fr=build(m,3,set())[3]
            sw=set(x for x in fr if rng.random()<.5)
            if rep==0: sw=set()
            if rep==1: sw=set(fr)
            co,K,V,E,F,free,cnt=check(m,3,sw,full=m<7)
            assert len(free)>=((m-3)**2-1)/3 and len(V)<=8*m/3+3
            for j,k in free: assert ((('B',j),('C',k+1)) in E)==((j,k) in sw)
        print('T2 m',m,'V',len(V),'free',len(free),'tets',len(K),'ok',flush=True)
    for m in (6,7,8):  # all switch choices: all labelled complexes different, same corners
        fr=build(m,3,set())[3]; Ks=set();Vs=set();sig=set()
        for r in range(2**len(fr)):
            K=build(m,3,{x for b,x in enumerate(fr) if r>>b&1})[6]
            Ks.add(frozenset(K)); Vs.add(frozenset(v for s in K for v in s))
            dg=Counter(v for s in K for v in s)
            sig.add(tuple(sorted(tuple(sorted(dg[v] for v in s)) for s in K)))
        print('all switches m',m,'choices',2**len(fr),'different',len(Ks),'corner sets',len(Vs),'types at least',len(sig),flush=True)
