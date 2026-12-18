"""Independent referee core (batch52). Exact integer arithmetic for dets and cone membership."""
import itertools, random
import numpy as np

def det4(a,b,c,d):
    # exact 4x4 determinant via Laplace on python ints/Fractions
    m=[a,b,c,d]
    def d3(r0,r1,r2):
        return (r0[0]*(r1[1]*r2[2]-r1[2]*r2[1]) - r0[1]*(r1[0]*r2[2]-r1[2]*r2[0]) + r0[2]*(r1[0]*r2[1]-r1[1]*r2[0]))
    s=0
    for j in range(4):
        minor=[[m[i][k] for k in range(4) if k!=j] for i in range(1,4)]
        s += (-1)**j * m[0][j]*d3(*minor)
    return s
def sgn(x): return (x>0)-(x<0)

def in_open_cone(u, Q):
    """u in int cone(Q0..Q3) iff Cramer coefficients all positive: det with Q_p replaced by u has sign of det Q."""
    D=sgn(det4(*Q)); assert D!=0
    for p in range(4):
        R=list(Q); R[p]=u
        if sgn(det4(*R))!=D: return False
    return True

def edges(n): return [(i,j) for i in range(n) for j in range(i+1,n)]

def build_M(P,u):
    """M[e,f] = s(e,f)[u in int cone(e u f)] for vertex-disjoint undirected edges e=(i<j) oriented i->j."""
    n=len(P); E=edges(n); m=len(E); M=np.zeros((m,m),dtype=np.int64)
    for a in range(m):
        i,j=E[a]
        for b in range(a+1,m):
            k,l=E[b]
            if len({i,j,k,l})<4: continue
            Q=[P[i],P[j],P[k],P[l]]
            if in_open_cone(u,Q):
                M[a,b]=M[b,a]=sgn(det4(*Q))
    return M

def check_gp(P,u=None):
    for Q in itertools.combinations(P,4):
        if det4(*Q)==0: return False
    if u is not None:
        for Q in itertools.combinations(P,3):
            if det4(*Q,u)==0: return False
    return True

def cyc_vec(n,cyc):
    E=edges(n); idx={e:k for k,e in enumerate(E)}; z=np.zeros(len(E),dtype=np.int64)
    L=len(cyc)
    for t in range(L):
        i,j=cyc[t],cyc[(t+1)%L]
        if i<j: z[idx[(i,j)]]+=1
        else: z[idx[(j,i)]]-=1
    return z

def simple_cycles(n,Lmax,Lmin=3):
    """directed simple cycles, canonical: smallest vertex first; both directions included."""
    out=[]
    for L in range(Lmin,Lmax+1):
        for s in range(n):
            for rest in itertools.permutations(range(s+1,n),L-1):
                out.append((s,)+rest)
    return out

def cycle_space_basis(n):
    E=edges(n); cols=[]
    for i in range(1,n):
        for j in range(i+1,n):
            cols.append(cyc_vec(n,[0,i,j]))
    return np.array(cols).T

def alt(n): return [tuple((-1)**k*x for x in (1,k,k*k,k**3)) for k in range(n)]
def randpts(n,R=1000,seed=0):
    rng=random.Random(seed)
    while True:
        P=[tuple(rng.randint(-R,R) for _ in range(4)) for _ in range(n)]
        if check_gp(P): return P
def randu(P,R=10**6,seed=1):
    rng=random.Random(seed)
    while True:
        u=tuple(rng.randint(-R,R) for _ in range(4))
        if check_gp(P,u): return u
def Dn(V): m=(V-1)//2; return m*(m-1)//2
