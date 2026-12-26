# B550 own library, exact rationals. d is a linear function on R^k; witness found by z3 (linear), then checked in Fractions.
from fractions import Fraction as F
import z3, random
def fr(m,v):
    q=m.eval(v,model_completion=True); return F(q.numerator_as_long(),q.denominator_as_long())
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def q(x): x=F(x); return z3.Q(x.numerator,x.denominator)
def ldot(d,c): return z3.Sum([q(c[i])*d[i] for i in range(len(c))])
def pair(T1,T2,C):
    """witness d (negative on T1 only, positive on T2 only, 0 on shared) or None=they cross"""
    k=len(C[T1[0]]); d=[z3.Real('d%d'%i) for i in range(k)]; s=z3.Solver()
    for c in set(T1)|set(T2):
        e=ldot(d,C[c])
        s.add(e==0 if (c in T1 and c in T2) else (e<0 if c in T1 else e>0))
    r=s.check(); assert r!=z3.unknown
    if r==z3.unsat: return None
    m=s.model(); w=[fr(m,x) for x in d]
    for c in set(T1)|set(T2):
        e=dot(w,C[c]); assert (e==0 if (c in T1 and c in T2) else (e<0 if c in T1 else e>0))
    return w
def common(Ts,C):
    """common heights: H and l_T with H(c)-l_T(c)=0 on T, >0 elsewhere"""
    names=sorted(set(c for T in Ts for c in T)|set(C)); k=len(C[names[0]]); s=z3.Solver()
    H={c:z3.Real('H_'+str(c)) for c in names}; L=[[z3.Real('l%d_%d'%(i,j)) for j in range(k)] for i in range(len(Ts))]
    for i,T in enumerate(Ts):
        for c in names:
            e=H[c]-ldot(L[i],C[c]); s.add(e==0 if c in T else e>0)
    r=s.check(); assert r!=z3.unknown
    if r==z3.unsat: return None
    m=s.model(); h={c:fr(m,H[c]) for c in names}; l=[[fr(m,x) for x in row] for row in L]
    for i,T in enumerate(Ts):
        for c in names:
            e=h[c]-dot(l[i],C[c]); assert (e==0 if c in T else e>0)
    return h,l
def lam(up,uq,ur):
    D=up[0]*uq[1]-up[1]*uq[0]
    return (ur[0]*uq[1]-ur[1]*uq[0])/D,(up[0]*ur[1]-up[1]*ur[0])/D
def a(c,t): return t*c[2]-c[3]
def Phi(p,q_,r,t):
    l,m=lam(p[:2],q_[:2],r[:2]); return l*a(p,t)+m*a(q_,t)-a(r,t)
