"""Referee's independent implementation, written from the definitions in CLAIMS.md only.
Facets come from Gale evenness (not from the authors' formula); the orientation is obtained by
propagating coherence across ridges (not from the authors' ordering) and then compared with it."""
import itertools, os, numpy as np
# path of the authors' package (for the scripts that read data/): override with the environment variable REVIEW_PKG
PKG=os.environ.get('REVIEW_PKG',os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','review-pair-2026-11-30'))
from fractions import Fraction

def gale_facets(V):
    out=[]
    for S in itertools.combinations(range(V),4):
        s=set(S); non=[k for k in range(V) if k not in s]; ok=True
        for a,b in itertools.combinations(non,2):
            if sum(1 for k in S if a<k<b)%2: ok=False;break
        if ok: out.append(S)
    return out

def perm_sign(p):
    p=list(p); s=1
    for i in range(len(p)):
        for j in range(i+1,len(p)):
            if p[i]>p[j]: s=-s
    return s

def oriented_facets(V):
    """coherently oriented facets (as ordered 4-tuples), by propagation over ridges; facet 0 fixed as sorted."""
    F=gale_facets(V); ridge={}
    for a,G in enumerate(F):
        for k in range(4):
            ridge.setdefault(G[:k]+G[k+1:],[]).append((a,k))
    assert all(len(v)==2 for v in ridge.values()), "not a pseudomanifold"
    eps={0:1}; stack=[0]
    while stack:
        a=stack.pop(); G=F[a]
        for k in range(4):
            r=G[:k]+G[k+1:]
            for (b,kb) in ridge[r]:
                if b==a: continue
                # induced orientation on ridge from sorted facet: (-1)^k ; coherent iff eps_a(-1)^k = - eps_b(-1)^kb
                e=-eps[a]*(-1)**k*(-1)**kb
                if b in eps: assert eps[b]==e, "non-orientable?"
                else: eps[b]=e; stack.append(b)
    out=[]
    for a,G in enumerate(F):
        out.append(G if eps[a]==1 else (G[1],G[0],G[2],G[3]))
    return out

def authors_order(V):
    """the ordering stated in CLAIMS.md: (i,i+1,j,j+1) indices mod V, as a dict frozenset -> tuple"""
    d={}
    for i in range(V):
        for j in range(V):
            S={i,(i+1)%V,j,(j+1)%V}
            if len(S)==4: d[frozenset(S)]=(i,(i+1)%V,j,(j+1)%V)
    return d

_cache={}
def FAC(V):
    if V not in _cache:
        F=oriented_facets(V); _cache[V]=np.array(F)
    return _cache[V]

class Ev:
    """all link degrees of a map C (V x 4 float array) at one generic u"""
    def __init__(s,C,u=None,rng=None):
        s.C=C; s.V=V=len(C); s.F=F=FAC(V)
        M=C[F].transpose(0,2,1)            # columns = facet vectors
        s.det=np.linalg.det(M); s.sg=np.sign(s.det)
        if u is None: u=(rng or np.random.default_rng()).standard_normal(4)
        s.u=u
        s.lam=np.linalg.solve(M,np.broadcast_to(u,(len(F),4))[...,None])[...,0]
        s.pos=s.lam>0
        s.mindet=np.abs(s.det).min(); s.minlam=np.abs(s.lam).min()
    def deg(s): return int((s.sg*s.pos.all(1)).sum())
    def w(s,T):
        T=list(T); F=s.F; tot=0
        inT=np.isin(F,T); has=inT.sum(1)==len(T)
        cov=(s.pos|inT).all(1)&has
        return int((s.sg*cov).sum())
    def all_w1(s):
        F=s.F; out=np.zeros(s.V,int); npos=s.pos.sum(1)
        for c in range(4):
            cov=(npos-s.pos[:,c])==3
            np.add.at(out,F[:,c],(s.sg*cov).astype(int))
        return out
    def all_w2(s):
        F=s.F; out=np.zeros((s.V,s.V),int); npos=s.pos.sum(1)
        for c in range(4):
            for e in range(c+1,4):
                cov=(npos-s.pos[:,c]-s.pos[:,e])==2
                v=(s.sg*cov).astype(int)
                np.add.at(out,(F[:,c],F[:,e]),v); np.add.at(out,(F[:,e],F[:,c]),v)
        return out

def cdist(x,y,V): return min((x-y)%V,(y-x)%V)
def bof(V): return (V-3)//2

# ---------- exact arithmetic (python ints / Fractions) ----------
def det_exact(M):
    n=len(M)
    if n==1: return M[0][0]
    if n==2: return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    t=0
    for j in range(n):
        if M[0][j]==0: continue
        t+=(-1)**j*M[0][j]*det_exact([r[:j]+r[j+1:] for r in M[1:]])
    return t
def sgn(a): return (a>0)-(a<0)

def exact_w(C,T,u,V=None):
    """exact link degree w_T at integer test vector u for integer map C (list of lists). T=() gives deg.
    Raises if u is not generic (some Cramer coefficient exactly 0)."""
    V=len(C); F=FAC(V); T=set(T); tot=0
    for G in F:
        G=[int(g) for g in G]
        if not T<=set(G): continue
        cols=[C[g] for g in G]
        D=det_exact([list(r) for r in zip(*cols)])
        assert D!=0, "facet determinant zero"
        ok=True
        for i,g in enumerate(G):
            cc=cols[:i]+[u]+cols[i+1:]
            Di=det_exact([list(r) for r in zip(*cc)])
            if g in T: continue
            if Di==0: raise ValueError("u not generic")
            if sgn(Di)!=sgn(D): ok=False
        if ok: tot+=sgn(D)
    return tot

# ---------- 3-space: wedge counts straight from RECORD 4.1 ----------
def omega(P,v,exact=False):
    """omega_v(Z): signed number of slot edges (j,j+1), j=v+2..v-3, crossing
    W_v={P_v - s(P_{v-1}-P_v) - t(P_{v+1}-P_v), s,t>0}; + when going from n_v<0 to n_v>0."""
    V=len(P); a=[P[(v-1)%V][i]-P[v][i] for i in range(3)]; a2=[P[(v+1)%V][i]-P[v][i] for i in range(3)]
    n=[a[1]*a2[2]-a[2]*a2[1],a[2]*a2[0]-a[0]*a2[2],a[0]*a2[1]-a[1]*a2[0]]
    tot=0; pat=[]
    for m in range(V-4):
        j=(v+2+m)%V; k=(j+1)%V
        q0=[P[j][i]-P[v][i] for i in range(3)]; q1=[P[k][i]-P[v][i] for i in range(3)]
        h0=sum(n[i]*q0[i] for i in range(3)); h1=sum(n[i]*q1[i] for i in range(3))
        s=0
        if (h0>0)!=(h1>0):
            # crossing point q = (h1*q0 - h0*q1)/(h1-h0);  q = -s a - t a2  with s,t>0 ?
            den=h1-h0; q=[(h1*q0[i]-h0*q1[i]) for i in range(3)]   # = den * crossing point
            # coefficients in basis (a,a2) of the plane: use cross products with n
            # q = alpha a + beta a2 : alpha = (q x a2).n/|n|^2, beta = (a x q).n/|n|^2
            qa2=[q[1]*a2[2]-q[2]*a2[1],q[2]*a2[0]-q[0]*a2[2],q[0]*a2[1]-q[1]*a2[0]]
            aq=[a[1]*q[2]-a[2]*q[1],a[2]*q[0]-a[0]*q[2],a[0]*q[1]-a[1]*q[0]]
            al=sum(qa2[i]*n[i] for i in range(3)); be=sum(aq[i]*n[i] for i in range(3))
            sd=1 if den>0 else -1
            if al*sd<0 and be*sd<0: s=1 if h1>h0 else -1
        tot+=s; pat.append('+' if s>0 else '-' if s<0 else '.')
    return tot,''.join(pat)
