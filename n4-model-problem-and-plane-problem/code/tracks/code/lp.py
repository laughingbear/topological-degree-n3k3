"""Exact linear test (z3, rationals): gradients and t fixed, points and heights unknown.
Which sets of members (k,x) [p_k, q_(k+s_x), hub x] have common heights?"""
import z3, sys, glob, itertools
from fractions import Fraction as F
def load(fn):
    L=[l.split() for l in open(fn)]; K,q,R=map(int,L[0]); r=[[F(z) for z in l] for l in L[1:]]
    return r[:K], r[K:K+q], r[K+q:K+q+R]
def Z(x): return z3.Q(x.numerator,x.denominator)
class T:
    def __init__(s,P,Q,H,members):   # P,Q lists of (g1,g2), H list of t, members list of (i,j,x)
        s.P,s.Q,s.H,s.M=P,Q,H,members; s.S=z3.SolverFor('QF_LRA'); s.lit={}
        c=[z3.Real('c%d'%i) for i in range(len(P))]; d=[z3.Real('d%d'%i) for i in range(len(Q))]; h=[z3.Real('h%d'%i) for i in range(len(H))]
        s.y={}
        for m in members:
            i,j,x=m; a,b,u,w=[z3.Real('%s_%d_%d_%d'%((n,)+m)) for n in 'abuw']; l=z3.Bool('M_%d_%d_%d'%m); s.lit[m]=l
            con=[]
            for n,p in enumerate(P):
                e=Z(p[0])*a+Z(p[1])*b+c[n]-u; con.append(e==0 if n==i else e>0)
            for n,p in enumerate(Q):
                e=Z(p[0])*a+Z(p[1])*b+d[n]-w; con.append(e==0 if n==j else e>0)
            for n,t in enumerate(H):
                e=h[n]-u-Z(t)*w; con.append(e==0 if n==x else e>0)
            for e in con: s.S.add(z3.Implies(l,e))
        s.rev={str(l):m for m,l in s.lit.items()}
    def ok(s,sub): return s.S.check([s.lit[m] for m in sub])==z3.sat
    def core(s,sub):
        sub=list(sub)
        if s.ok(sub): return None
        k=[s.rev[str(l)] for l in s.S.unsat_core()]
        for m in list(k):
            t=[z for z in k if z!=m]
            if not s.ok(t): k=t
        return tuple(sorted(k,key=lambda m:(m[2],m[0])))
    def allcores(s,maxsize=12):
        """all minimal contradictory sets up to maxsize, by growing"""
        out=[]
        for n in range(2,maxsize+1):
            for c in itertools.combinations(s.M,n):
                if any(set(k)<=set(c) for k in out): continue
                if not s.ok(c): out.append(c)
        return out
def track(K,R,sh): return [(k,k+sh[x],x) for x in range(R) for k in range(K)]
if __name__=='__main__':
    import time
    sh=[int(z) for z in sys.argv[1]]
    for fn in sys.argv[2:]:
        P,Q,X=load(fn); t0=time.time(); A=T([p[:2] for p in P],[q[:2] for q in Q],[x[0] for x in X],track(len(P),len(X),sh))
        ang=lambda L,sg: ' '.join(str(i) for i in sorted(range(len(L)),key=lambda i:L[i][1]/L[i][0]))
        print(fn,'all:',A.ok(A.M),'p by angle:',ang(P,1),'| q by angle (steepest first):',ang(Q,1),'time %.1f'%(time.time()-t0),flush=True)
        if len(A.M)<=9: continue
        seen=set()
        for miss in A.M:
            if A.ok([m for m in A.M if m!=miss]): print('   full without',miss)
        for r in range(6):
            import random; M=A.M[:]; random.Random(r).shuffle(M)
            # deletion filter in random order
            k=M[:]
            if A.ok(k): break
            for m in M:
                t=[z for z in k if z!=m]
                if not A.ok(t): k=t
            seen.add(tuple(sorted(k,key=lambda m:(m[2],m[0]))))
        for k in seen: print('   minimal:',len(k),k)
