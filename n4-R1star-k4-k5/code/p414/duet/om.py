import itertools, numpy as np, random
from fractions import Fraction
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
class Conf:
    def __init__(s,G): s.G=[tuple(int(x) for x in g) for g in G]; s.N=len(G); s.k=s.N//2-1; s._d={}
    def d(s,i,j,l):
        key=(i,j,l)
        if key not in s._d: s._d[key]=det3(s.G[i],s.G[j],s.G[l])
        return s._d[key]
    def dep(s,Q):
        a,b,c,dd=sorted(Q); return (s.d(b,c,dd),-s.d(a,c,dd),s.d(a,b,dd),-s.d(a,b,c))
    def generic(s): return all(s.d(*t)!=0 for t in itertools.combinations(range(s.N),3))
    def pos(s,Q):
        v=s.dep(Q); return 1 if all(x>0 for x in v) else (-1 if all(x<0 for x in v) else 0)
    def pairs(s):
        return [(i,j) for i in range(1,s.N) for j in range(i+2,s.N) if s.pos((i-1,i,j-1,j))]
    def iota(s,i,j): return -1 if s.d(i,j-1,j)>0 else 1
    def sigma(s,Q,h):  # raw lifting sign on sorted Q
        Q=tuple(sorted(Q)); v=sum(x*h[l] for x,l in zip(s.dep(Q),Q)); assert v!=0; return 1 if v>0 else -1
    def face(s,T):
        T=tuple(sorted(T)); on=[]
        for e in itertools.combinations(range(6),2):
            Q=tuple(x for p,x in enumerate(T) if p not in e)
            if s.pos(Q): on.append(e)
        adj={v:[] for v in range(6)}
        for e in on: adj[e[0]].append(e[1]); adj[e[1]].append(e[0])
        verts=[v for v in range(6) if adj[v]]
        if not verts: return []
        assert all(len(adj[v])==2 for v in verts)
        start=verts[0]; prev=None; cur=start; order=[]
        while True:
            nxt=[u for u in adj[cur] if u!=prev] if prev is not None else [adj[cur][0]]
            nxt=nxt[0]; order.append(tuple(sorted((cur,nxt)))); prev,cur=cur,nxt
            if cur==start: break
        assert len(order)==len(on)
        return [tuple(x for p,x in enumerate(T) if p not in e) for e in order]
def allowed5(C,T,trials=4000,rng=None):
    rng=rng or np.random.default_rng(0); T=tuple(sorted(T)); subs=[tuple(x for x in T if x!=c) for c in T]
    pats=set()
    for _ in range(trials):
        h={l:rng.normal() for l in T}; pats.add(tuple(C.sigma(Q,h) for Q in subs))
    return subs,pats
def randconf(N,rng,R=30):
    while True:
        C=Conf([tuple(rng.integers(-R,R+1,3)) for _ in range(N)])
        if C.generic(): return C
def zigzag(N):
    # alternating configuration: (-1)^i (1,t,t^2), t=i
    return Conf([tuple((-1)**i*x for x in (1,i,i*i)) for i in range(N)])
def allowed5_exact(C,T):
    T=tuple(sorted(T)); subs=[tuple(x for x in T if x!=c) for c in T]
    A=np.zeros((5,5))
    for r,Q in enumerate(subs):
        for x,l in zip(C.dep(Q),Q): A[r,T.index(l)]=float(x)
    # rows lie in 2-dim space; get coordinates
    U,S,Vt=np.linalg.svd(A); B=Vt[:2]          # row space basis
    co=A@B.T                                    # 5 x 2 coords
    ang=sorted([np.arctan2(*(-c[0],c[1])) %np.pi for c in co])  # normal line angles
    crit=sorted(set([a for a in ang]+[a+np.pi for a in ang]))
    pats=set()
    for i in range(len(crit)):
        a=(crit[i]+crit[(i+1)%len(crit)]+(2*np.pi if i==len(crit)-1 else 0))/2
        w=np.array([np.cos(a),np.sin(a)]); s=co@w
        assert np.all(np.abs(s)>1e-9)
        pats.add(tuple(int(np.sign(x)) for x in s))
    return subs,pats
