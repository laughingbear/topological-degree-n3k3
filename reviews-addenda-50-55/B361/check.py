# own exact check of the Lean-defined complex; integers after scaling the A_i
import itertools, random, sys
from collections import Counter
from fractions import Fraction as Fr
def det(M):
    M=[list(r) for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
def build(n,st,Mm=1):
    q=4*(Mm+n+1); P=lambda j:Mm+j+1
    def vec(x):
        t,i=x
        if t=='B': return (1,-P(i),0,q**(2*i+1))
        if t=='C': return (1,P(i),q**(2*i+2),0)
        if t=='A': return (0,0,1,q**(2*i)) if i>=0 else (0,0,q**(-2*i),1)  # positive multiple
        return (-1,0,-q**2,-q)
    A=lambda i:('A',i); B=lambda j:('B',j); C=lambda k:('C',k); o=('o',0)
    nr=lambda j: st(j,n-1)<j-(n-1)
    nt=lambda k: not st(n-1,k)<n-1-k
    nx=lambda j: j+1<n and nr(j+1) and st(j,n-1)==st(j+1,n-1)
    pv=lambda j: j>=1 and nr(j-1) and st(j-1,n-1)==st(j,n-1)
    T=[]
    for j in range(n):
        for k in range(n):
            s=st(j,k); a=A(s)
            if k==0 or st(j,k-1)!=s: T.append((a,B(j+1),B(j),C(k)))
            if (k+1<n and s!=st(j,k+1)) or (k+1==n and not nr(j)): T.append((a,B(j),B(j+1),C(k+1)))
            if j==0 or st(j-1,k)!=s: T.append((a,C(k),B(j),C(k+1)))
            if (j+1<n and s!=st(j+1,k)) or (j+1==n and not nt(k)): T.append((a,B(j+1),C(k),C(k+1)))
    G=[(B(j+1),B(j),C(0)) for j in range(n)]+[(C(k),B(0),C(k+1)) for k in range(n)]
    for j in range(n):
        if nr(j):
            a=A(st(j,n-1)); G.append((a,B(j),B(j+1)))
            if not nx(j): G.append((a,B(j+1),C(n)))
            if not pv(j): G.append((a,C(n),B(j)))
        else: G.append((B(j),B(j+1),C(n)))
    for k in range(n):
        if nt(k):
            a=A(st(n-1,k)); G+=[(a,C(k),C(k+1)),(a,C(k+1),B(n)),(a,B(n),C(k))]
        else: G.append((B(n),C(k),C(k+1)))
    return T+[(o,g[1],g[0],g[2]) for g in G],vec
def check(n,st,Mm=1,trials=60,allpairs=False):
    K,vec=build(n,st,Mm)
    S=[frozenset(t) for t in K]
    ok={}
    ok['no repeats']=len(set(S))==len(S) and all(len(s)==4 for s in S)
    ok['det>0']=all(det([vec(x) for x in t])>0 for t in K)
    c=Counter(frozenset(f) for s in S for f in itertools.combinations(s,3))
    ok['2 per triangle']=set(c.values())=={2}
    V=set().union(*S); E={frozenset(e) for s in S for e in itertools.combinations(s,2)}
    ok['Euler']=len(V)-len(E)+len(c)-len(S)==0
    # vertex links: connected closed surfaces with chi 2
    lk=True
    for v in V:
        tr=[s-{v} for s in S if v in s]
        ed={frozenset(e) for t in tr for e in itertools.combinations(t,2)}; ve=set().union(*tr)
        seen={next(iter(ve))}; ch=True
        while ch:
            ch=False
            for e in ed:
                if len(e&seen)==1: seen|=e; ch=True
        lk&= len(ve)-len(ed)+len(tr)==2 and seen==ve
    ok['links are 2-spheres']=lk
    # directions: random, including ones tilted towards corners
    rnd=random.Random(5); vl=sorted(V); good=True; hits=set()
    def cnt(z):
        pos=0;zero=0
        for idx,t in enumerate(K):
            R=[vec(x) for x in t]; d=[det(R[:i]+[z]+R[i+1:]) for i in range(4)]
            if min(d)>0: pos+=1; hits.add(idx)
            elif min(d)==0: zero+=1
        return pos,zero
    big=max(abs(x) for v in vl for x in vec(v))
    for r in range(trials):
        m=r%3
        if m==0: z=[rnd.randint(-10**6,10**6) for _ in range(4)]
        elif m==1: # sizes of very different order
            z=[rnd.choice([-1,1])*int(big**rnd.random()*rnd.randint(1,1000)) for _ in range(4)]
        else: # random positive combination of 3 corners with opposite-sign noise
            z=[rnd.randint(-50,50) for _ in range(4)]
            for v in rnd.sample(vl,3):
                w=rnd.randint(1,10**4); z=[a+w*b for a,b in zip(z,vec(v))]
        p,zr=cnt(z)
        if zr==0: good&=(p==1)
        else: good&=(p==0)
    # an interior point of every tetrahedron must be in no other (closed) cone
    for t in K:
        R=[vec(x) for x in t]; z=[sum(rnd.randint(1,9)*0+w*r[i] for w,r in zip((3,5,7,11),R)) for i in range(4)]
        good&=(cnt(z)==(1,0))
    ok['directions once']=good
    return len(V),len(E),len(S),ok,S,V
bad=0
def rep(name,r,extra=''):
    global bad
    b=[k for k,v in r[3].items() if not v]; bad+=bool(b)
    print(name,r[:3],'ALL OK' if not b else 'FAIL '+str(b),extra,flush=True)
page={3:(9,31,22,4),4:(12,51,39,8),5:(15,75,60,12),6:(18,103,85,18),7:(21,135,114,24)}
for m in range(3,8):
  for Mm in (1,2):
    n=m-1; r=check(n,lambda j,k:2*((j-k)//2),Mm)
    mem=[frozenset({('A',j-k),('B',j),('C',k)}) for j in range(n+1) for k in range(n+1) if j%2==k%2 and (j,k)!=(n,0)]
    mok=all(any(t<=s for s in r[4]) for t in mem) and all(len(a&b)<=1 for a,b in itertools.combinations(mem,2)) and len(mem)==m*m//2
    bad+=not mok or (len(r[0:3]) and (r[0],r[1],r[2],len(mem))!=page[m])
    rep(f'rule2 m={m} M={Mm}',r,f'members {len(mem)} ok={mok} page {page[m]}')
# rule 3
for n in (4,5,6,7):
    free=[(j,k) for j in range(1,n-1) for k in range(1,n-1) if (j-k)%3==2]
    subs=[set(s) for r in range(len(free)+1) for s in itertools.combinations(free,r)]
    if len(subs)>16: subs=[set(),set(free)]+random.Random(1).sample(subs,6)
    seen=set();vs=set()
    for s in subs:
        st=lambda j,k:((j-k+1) if (j==0 or (j,k) in s) else (j-k-2)) if (j-k)%3==2 else 3*((j-k)//3)
        r=check(n,st); seen.add(frozenset(r[4])); vs.add(frozenset(r[5]))
        want=1+(n-1)//3+n//3+1+2*(n+1)
        ed=all((any({('B',j),('C',k+1)}<=t for t in r[4]))==((j,k) in s) for j,k in free)
        bad+=(r[0]!=want) or not ed
        rep(f'rule3 n={n} free={len(free)} s={sorted(s)}',r,f'V wanted {want} edge test {ed}')
    print(' different complexes',len(seen),'of',len(subs),' corner sets',len(vs)); bad+=len(seen)!=len(subs) or len(vs)!=1
print('PROBLEMS',bad)
