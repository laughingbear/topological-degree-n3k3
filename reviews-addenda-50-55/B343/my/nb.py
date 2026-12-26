# grow shapes with all edges present; exact integers (python ints via object dets for final check)
import numpy as np, itertools as it, random
from collections import Counter
from fractions import Fraction as F
def det4(M):
    # exact Laplace for 4x4 ints
    def d3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    s=0
    for i in range(4):
        r=[[M[j][m] for m in range(1,4)] for j in range(4) if j!=i]
        s+=(-1)**i*M[i][0]*d3(*r)
    return s
def facets(P):
    n=len(P);out=[]
    for S in it.combinations(range(n),4):
        p=P[S[0]];A=[[x-y for x,y in zip(P[i],p)] for i in S[1:]]
        # normal vector
        nrm=[]
        for c in range(4):
            r=[[row[m] for m in range(4) if m!=c] for row in A]
            nrm.append((-1)**c*(r[0][0]*(r[1][1]*r[2][2]-r[1][2]*r[2][1])-r[0][1]*(r[1][0]*r[2][2]-r[1][2]*r[2][0])+r[0][2]*(r[1][0]*r[2][1]-r[1][1]*r[2][0])))
        sg=0;ok=True
        for q in range(n):
            if q in S: continue
            v=sum(a*(x-y) for a,x,y in zip(nrm,P[q],p))
            if v==0: return None
            t=1 if v>0 else -1
            if sg==0: sg=t
            elif t!=sg: ok=False;break
        if ok: out.append(S)
    return out
def deg(P):
    f=facets(P)
    if f is None or len(f)!=len(P)*(len(P)-3)//2: return None   # max iff all edges
    c=Counter()
    for S in f:
        for e in it.combinations(S,2): c[e]+=1
    return c if len(c)==len(P)*(len(P)-1)//2 else None
def grow(P,rng,tries=4000):
    n=len(P)
    for _ in range(tries):
        # new point close to a corner, or an edge/face, pushed outward: affine combination
        k=rng.choice([1,2,2,3,3,4]);S=rng.sample(range(n),k)
        w=[0]*n;B=10**rng.choice([1,2,3,4])
        for i in S:w[i]+=rng.randint(1,20)*B
        for i in rng.sample(range(n),min(n,5)): w[i]+=rng.randint(-20,20)
        t=sum(w)
        if t<=0: continue
        x=[F(sum(a*p[c] for a,p in zip(w,P)),t) for c in range(4)]
        Q=[list(map(lambda z:z*10**6,p)) for p in P]
        x=[int(z*10**6) for z in x]
        d=deg(Q+[x]) if n>8 or True else None
        if d:
            g=0
            import math
            for p in Q+[x]:
                for z in p:g=math.gcd(g,z)
            return Q+[x],d
    return None
