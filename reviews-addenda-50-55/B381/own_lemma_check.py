# sanity check (not a proof) of Lemma 1, Lemma 2 and the Corollary on all monotone flips, small m. Corners 1..m.
import itertools, sys
def tris_of(i,j):
    if j-i<2: return [frozenset()]
    r=[]
    for k in range(i+1,j):
        add=set()
        if k-i>=2: add.add((i,k))
        if j-k>=2: add.add((k,j))
        for x in tris_of(i,k):
            for y in tris_of(k,j): r.append(frozenset(x|y|add))
    return r
def triangles(m,T):
    E=set(T)|{(i,i+1) for i in range(1,m)}|{(1,m)}
    return [t for t in itertools.combinations(range(1,m+1),3) if (t[0],t[1]) in E and (t[1],t[2]) in E and (t[0],t[2]) in E]
def central(m,T,p,q):
    c=[t for t in triangles(m,T) if t[0]<=p<t[1]<=q<t[2]]
    assert len(c)==1, "Lemma 1 fails"
    return c[0]
def upflips(m,T):
    E=set(T)|{(i,i+1) for i in range(1,m)}|{(1,m)}
    out=[]
    for (a,c) in T:
        b=[x for x in range(a+1,c) if (a,x) in E and (x,c) in E][0]
        d=[x for x in list(range(1,a))+list(range(c+1,m+1)) if (min(a,x),max(a,x)) in E and (min(c,x),max(c,x)) in E][0]
        if d>c: out.append(frozenset(T-{(a,c)}|{(b,d)}))
    return out
for m in range(4,10):
    allT=tris_of(1,m); nfl=0
    for T in allT:
        for T2 in upflips(m,T):
            nfl+=1
            for p in range(1,m-1):
                for q in range(p+1,m):
                    x=central(m,T,p,q); y=central(m,T2,p,q)
                    ch=[y[i]-x[i] for i in range(3)]
                    assert sum(1 for v in ch if v)<=1, "more than one corner changes"
                    assert ch[0]>=0 and ch[1]<=0 and ch[2]>=0, "Lemma 2 direction fails"
    print('m=%d: %d triangulations, %d monotone flips, all (p,q): one central triangle; a never falls, b never rises, c never falls; at most one corner moves'%(m,len(allT),nfl))
