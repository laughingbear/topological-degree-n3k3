"""Wrapper for lkd.so: certified-float lk with structural identifiers.  Screw P(V;a,b): label j=1..V, vertex
C_{a,b}(2*pi*j/V) = (cos a t, sin a t, cos b t, sin b t), identifier (2aj mod 2V, 2bj mod 2V), NID = 2V."""
import ctypes, math, random, os
import numpy as np
lib=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lkd.so'))
DP=ctypes.POINTER(ctypes.c_double); LP=ctypes.POINTER(ctypes.c_long)
lib.lk.argtypes=[DP,LP,ctypes.c_int,DP,LP,ctypes.c_int,DP,DP,ctypes.c_long,ctypes.POINTER(ctypes.c_int)]
class Deg(Exception): pass
class Poly:
    def __init__(s,X,I,nid): s.X=np.ascontiguousarray(X,dtype=float); s.I=np.ascontiguousarray(I,dtype=np.int64); s.nid=nid
    def __len__(s): return len(s.X)
    def neg(s): return Poly(-s.X,(s.I+s.nid//2)%s.nid,s.nid)
    def sub(s,idx): return Poly(s.X[idx],s.I[idx],s.nid)
    def halves(s):  # H = even labels (positions 1,3,..), Q = odd labels (positions 0,2,..)
        V=len(s); return s.sub(list(range(1,V,2))), s.sub(list(range(0,V,2)))
    def twist(s):   # negate odd labels (positions 0,2,...)
        X=s.X.copy(); I=s.I.copy()
        for p in range(0,len(s),2): X[p]=-X[p]; I[p]=(I[p]+s.nid//2)%s.nid
        return Poly(X,I,s.nid)
def screw(V,a,b):
    t=[2*math.pi*j/V for j in range(1,V+1)]
    X=[(math.cos(a*x),math.sin(a*x),math.cos(b*x),math.sin(b*x)) for x in t]
    I=[((2*a*j)%(2*V),(2*b*j)%(2*V)) for j in range(1,V+1)]
    return Poly(X,I,2*V)
def perturbed(P,eta,rng):
    V=len(P); X=P.X+eta*rng.standard_normal(P.X.shape)
    I=[(4*j+1,0) for j in range(V)]   # unique ids, negatives (4j+1+2V',2V') never coincide with originals
    return Poly(X,I,10**9)
def _lk(K,L,c,aux):
    d=ctypes.c_int(0)
    r=lib.lk(K.X.ctypes.data_as(DP),K.I.ctypes.data_as(LP),len(K),L.X.ctypes.data_as(DP),L.I.ctypes.data_as(LP),len(L),
             (ctypes.c_double*4)(*c),(ctypes.c_double*4)(*aux),K.nid,ctypes.byref(d))
    return r,d.value
def lk(K,L,seed=0,need=2,tries=12):
    """value agreed by `need` independent cone points without any flag; Deg if K,L touch or no clean evaluation."""
    rng=random.Random(seed); vals=[]
    assert K.nid==L.nid
    for _ in range(tries):
        c=[rng.uniform(-1,1) for _ in range(4)]; aux=[rng.uniform(-1,1) for _ in range(4)]
        r,d=_lk(K,L,c,aux)
        if not d: vals.append(r)
        if len(vals)>=need: break
    if len(vals)<need: raise Deg('no clean evaluation')
    if len(set(vals))>1: raise RuntimeError('cone dependence %s'%vals)
    return vals[0]
def safe(f,*a):
    try: return f(*a)
    except Deg: return None
def x(P): return lk(P,P.neg())
def x2(P):
    H,Q=P.halves(); return lk(P,H.neg())+lk(P,Q.neg())
def sigma(P):
    H,Q=P.halves(); return lk(H,H.neg())+lk(Q,Q.neg())
def parts(P):
    H,Q=P.halves(); return dict(x=safe(x,P),lkH=safe(lk,P,H.neg()),lkQ=safe(lk,P,Q.neg()),xH=safe(x,H),xQ=safe(x,Q))
