# reader's own program for Theorem C; exact integers
import random
from itertools import combinations
from collections import Counter
random.seed(7)
def det(M):
    M=[list(r) for r in M];n=len(M);s=1;p=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[-1][-1]
def norm(vs,r): # w with w.x=det(vs..,x)
    return [det([*vs,[int(i==j) for j in range(r)]]) for i in range(r)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def hull(p): # convex hull of points R^4 -> facets
    v=[[1,*x] for x in p];F=[]
    for s in combinations(range(len(p)),4):
        w=norm([v[i] for i in s],5);S=[dot(w,v[i]) for i in range(len(p)) if i not in s]
        assert 0 not in S
        if all(x>0 for x in S) or all(x<0 for x in S): F.append(frozenset(s))
    return set(F)
def closure(F): return {frozenset(s) for f in F for r in range(1,5) for s in combinations(sorted(f),r)}
def splits(v,r):
    n=len(v);out=set();half=False
    for s in combinations(range(n),r-1):
        w=norm([v[i] for i in s],r);S={i:dot(w,v[i]) for i in range(n) if i not in s}
        if 0 in S.values(): return None,None
        P=frozenset(i for i in S if S[i]>0)
        if len(P) in(0,len(S)): half=True
        for q in range(r):
            for e in combinations(s,q): W=P|set(e);out.add(W);out.add(frozenset(range(n))-W)
    return {W for W in out if 0<len(W)<n},half
def cov(K,v,r,z): # relatively open cones containing z, z generic: only full-dimensional for r=4
    c=0
    for f in K:
        D=det([v[i] for i in sorted(f)]);ok=True;g=sorted(f)
        for i in range(4):
            M=[v[x] for x in g];M[i]=z;d=det(M)
            if d==0: return None
            if d*D<0: ok=False;break
        c+=ok
    return c
res=Counter()
for rep in range(1500):
    n=random.choice([6,7,8]);s=random.choice([8,30])
    p=[[random.randint(-s,s) for _ in range(4)] for _ in range(n)]
    try: K=hull(p)
    except AssertionError: continue
    if len({i for f in K for i in f})<n: continue
    F=closure(K)
    if rep%2: # r=5: move points a little / a lot, or replace signs
        t=rep//2%3;q=[[x+random.randint(-[1,4,25][t],[1,4,25][t]) for x in y] for y in p]
        v=[[1,*x] for x in q]
        if rep//2%7==0: v=[[random.choice([-1,1])*y for y in x] for x in v]
        S,h=splits(v,5)
        if S is None: continue
        good=all(sum(-(-1)**len(f) for f in F if f<=W)==1 for W in S)
        if h:
            # convex position test for vectors in an open half-space: facets of the cone
            H={frozenset(x) for x in combinations(range(n),4) if len({dot(norm([v[i] for i in x],5),v[i])>0 for i in range(n) if i not in x})==1}
            assert good==(H==K); res['r5 halfspace good=%s'%good]+=1
        else: assert not good; res['r5 no halfspace, never good']+=1
    else:
        t=rep//2%4
        z=[random.randint(-s//4,s//4) for _ in range(4)] if t%2 else [random.randint(-s,s) for _ in range(4)]
        j=0 if t<2 else random.choice([1,6])
        v=[[a-b+random.randint(-j,j) for a,b in zip(x,z)] for x in p]
        S,h=splits(v,4)
        if S is None: continue
        good=all(sum(-(-1)**len(f) for f in F if f<=W)==1 for W in S)
        if good or True:
            cs=Counter()
            for _ in range(40):
                y=[random.randint(-99,99) for _ in range(4)]
                if h and _%2: # inside P
                    y=[sum(k*x[i] for k,x in zip([random.randint(1,9) for _ in v],v)) for i in range(4)]
                c=cov(K,v,4,y)
                if c is None: continue
                inside=None
                if h: 
                    inside=all((lambda w,ss:(dot(w,y)>0)==(ss.pop()) if len(ss)==1 else True)(w,{dot(w,v[i])>0 for i in range(n) if i not in x}) for x in combinations(range(n),3) for w in [norm([v[i] for i in x],4)])
                cs[c,inside]+=1
            if good: assert set(cs)<=({(1,None)} if not h else {(2,True),(0,False)}),(cs,h)
            res['r4 halfspace=%s good=%s'%(h,good)]+=1
print(dict(res))
