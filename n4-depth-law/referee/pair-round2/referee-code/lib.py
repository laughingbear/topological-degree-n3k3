# Referee's own library, written from the definitions in CLAIMS.md (not from the authors' code).
import numpy as np, itertools
from fractions import Fraction as Fr

def facets(V):
    out=[]; seen=set()
    for i in range(V):
        for j in range(V):
            a,b,c,d=i,(i+1)%V,j,(j+1)%V
            if len({a,b,c,d})<4: continue
            k=frozenset((a,b,c,d))
            if k in seen: continue
            seen.add(k); out.append((a,b,c,d))
    assert len(out)==V*(V-3)//2
    return out

def lam(C,F,u):
    """coefficients of u in each facet basis and determinant signs"""
    M=C[np.array(F)]                      # nF x 4 x 4, rows = vectors
    L=np.linalg.solve(np.transpose(M,(0,2,1)),np.broadcast_to(u,(len(F),4))[...,None])[...,0]
    return L,np.sign(np.linalg.det(M))

def deg(C,F,u):
    L,s=lam(C,F,u); return int(round((s*(L>0).all(1)).sum()))

def wT(C,F,u,T):
    L,s=lam(C,F,u); T=set(T); tot=0
    for g,G in enumerate(F):
        if T<=set(G) and all(L[g,k]>0 for k in range(4) if G[k] not in T): tot+=int(s[g])
    return tot

def neg(C,U):
    D=C.copy(); D[list(U)]*=-1; return D

# ---------- exact versions (Fractions) ----------
def det_ex(rows):
    n=len(rows); A=[list(r) for r in rows]; d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: A[i],A[p]=A[p],A[i]; d=-d
        d*=A[i][i]
        for r in range(i+1,n):
            f=A[r][i]/A[i][i]
            if f: A[r]=[a-f*b for a,b in zip(A[r],A[i])]
    return d
def sgn(x): return (x>0)-(x<0)
def w_ex(C,F,u,T):
    """exact w_T (T may be empty: degree). C,u lists of Fractions. Raises if a determinant vanishes."""
    T=set(T); tot=0
    for G in F:
        if not T<=set(G): continue
        rows=[C[g] for g in G]; d=det_ex(rows); assert d!=0
        ok=True
        for k in range(4):
            if G[k] in T: continue
            r2=list(rows); r2[k]=u; dk=det_ex(r2); assert dk!=0
            if sgn(dk)!=sgn(d): ok=False;break
        if ok: tot+=sgn(d)
    return tot
def toFr(C): return [[Fr(float(x)) for x in row] for row in np.asarray(C)]

# ---------- 3-space: wedge counts ----------
def wedge_cross(P,v,j,V):
    """signed crossing (+1,-1,0) of W_v by the edge (P_j,P_{j+1}); + from n_v<0 to n_v>0"""
    Pv=P[v]; a=P[(v-1)%V]-Pv; a2=P[(v+1)%V]-Pv; n=np.cross(a,a2)
    p,q=P[j%V],P[(j+1)%V]
    # p + tau (q-p) = Pv - s a - t a2
    A=np.array([q-p,a,a2]).T
    try: tau,s,t=np.linalg.solve(A,Pv-p)
    except np.linalg.LinAlgError: return 0
    if 0<tau<1 and s>0 and t>0: return 1 if n@(p-Pv)<0 else -1
    return 0
def slots(v,V): return [ (v+2+m)%V for m in range(V-4) ]      # slot m+1 = edge (j,j+1), j=v+2+m
def omega(P,v,V,pattern=False):
    pat=[wedge_cross(P,v,j,V) for j in slots(v,V)]
    return (sum(pat),pat) if pattern else sum(pat)
def lift(P,x,y):
    V=len(P); C=np.hstack([P,np.ones((V,1))]); C[[x,y]]*=-1; return C
def read_hits(fn,cap=None):
    """cap: keep at most this many hits per header key (V,d,mode,sg,cap)"""
    import collections
    hits=[]; cur=None; cnt=collections.Counter()
    for line in open(fn):
        if line.startswith('HIT'):
            hd=dict(kv.split('=') for kv in line.split()[1:]); key=(hd['V'],hd['d'],hd['mode'],hd['sg'],hd['cap']); cnt[key]+=1
            if cap is not None and cnt[key]>cap: cur=None; continue
            cur={'head':hd,'C':[],'L':None}; hits.append(cur)
        elif cur is None: continue
        elif line.startswith('L '): cur['L']=np.array(line.split()[1:],float)
        else: cur['C'].append([float(t) for t in line.split()])
    for h in hits: h['C']=np.array(h['C'])
    return hits
