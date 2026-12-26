"""random real shapes (convex hulls in R^4, all pairs of corners joined), and the geometry of their stars"""
import numpy as np, itertools as I, random
from scipy.spatial import ConvexHull
def facets(X): 
    return [tuple(sorted(map(int,s))) for s in ConvexHull(X).simplices]
def neigh(X):
    try: F=facets(X)
    except Exception: return None
    n=len(X)
    if len(set(x for f in F for x in f))<n: return None
    E=set(e for f in F for e in I.combinations(f,2))
    return F if len(E)==n*(n-1)//2 else None
def start(V,rng):
    t=np.sort(rng.uniform(-1,1,V))
    a=2*np.pi*np.arange(V)/V+rng.uniform(-.3,.3,V)/V
    return np.c_[np.cos(a),np.sin(a),np.cos(2*a),np.sin(2*a)]
def walk(X,rng,steps):
    F=neigh(X);assert F
    for _ in range(steps):
        i=rng.integers(len(X));s=10**rng.uniform(-2.5,.3)
        Y=X.copy()
        if rng.random()<.3:  # beyond few facets of the rest: sew-like move: near a random facet flag
            j=rng.integers(len(X));Y[i]=X[j]+rng.normal(size=4)*s*.3
        else: Y[i]=X[i]+rng.normal(size=4)*s
        G=neigh(Y)
        if G: X=Y;F=G
    return X,F
def key(F,V):
    d=np.zeros((V,V),int)
    for f in F:
        for a,b in I.permutations(f,2): d[a,b]+=1
    return tuple(sorted(tuple(sorted(r)) for r in d))
def ring(F,p,q):
    nb={}
    for f in F:
        if p in f and q in f:
            a,b=[x for x in f if x not in(p,q)];nb.setdefault(a,[]).append(b);nb.setdefault(b,[]).append(a)
    s=min(nb);R=[s];prev=None;c=s
    while True:
        n=[x for x in nb[c] if x!=prev] ;prev,c=c,n[0]
        if c==s: break
        R.append(c)
    return R
def gsign(X):
    A=np.c_[np.ones(len(X)),X]
    def g(*t): return 1 if np.linalg.det(A[list(t)])>0 else -1
    return g
def star(X,F,p,q):
    """ring oriented with g(p,q,c,c',c'')=+, tree nodes (a,b,c,d) in circular order with ac side of the q-fan"""
    g=G_or(X);R=ring(F,p,q);k=len(R)
    if g(p,q,*R[:3])<0: R=R[::-1]
    def beyond(T,x0=None):
        s={1:[],-1:[]}
        for x in range(len(X)):
            if x not in T: s[g(*T,x)].append(x)
        return s
    nodes=[]
    for a in I.combinations(range(k),4):
        T=[R[i] for i in a];s=beyond(T)
        if sorted(s[1])==sorted((p,q)) or sorted(s[-1])==sorted((p,q)):
            a=list(a)
            # rotate so that {a,c,p},{b,d,q}: q and d on opposite sides of p a b c
            if g(p,T[0],T[1],T[2],q)==g(p,T[0],T[1],T[2],T[3]): a=a[1:]+a[:1]
            nodes.append(tuple(a))
    return R,nodes
def G_or(X):
    g0=gsign(X);C={}
    from signmodel import par
    def g(*t):
        s=tuple(sorted(t))
        if s not in C: C[s]=g0(*s)
        return par(t)*C[s]
    return g
