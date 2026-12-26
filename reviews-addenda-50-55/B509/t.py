# exact (Fractions). vectors in R^d; member test: is there L, 0 on the triple, >0 on all others
from fractions import Fraction as F
import random, itertools, sys, functools
def null(M,d):
    M=[r[:] for r in M]; piv=[]; r=0
    for c in range(d):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; z=M[r][c]; M[r]=[x/z for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                z=M[i][c]; M[i]=[x-z*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    out=[]
    for f in range(d):
        if f in piv: continue
        v=[F(0)]*d; v[f]=F(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        out.append(v)
    return out
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def member(T,O):
    N=null([list(t) for t in T],5)
    assert len(N)==2
    c=[(dot(N[0],o),dot(N[1],o)) for o in O]
    # want (s,r) with s*c0+r*c1>0 for all: cone given by two extreme normals
    lo=hi=None
    if any(x==(0,0) for x in c): return None
    cr=lambda u,v:u[0]*v[1]-u[1]*v[0]
    lo=hi=c[0]           # normals' cone spanned from lo (cw) to hi (ccw), must stay < 180
    for x in c[1:]:
        a,b=cr(lo,x),cr(hi,x)
        if cr(lo,hi)==0:
            if a==0:
                if dot(lo,x)<0: return None
                continue
            if a>0: hi=x
            else: lo=x
        elif a>=0 and b<=0:
            if a==0 and dot(lo,x)<0: return None
            if b==0 and dot(hi,x)<0: return None
        elif b>0:
            if a<=0: return None
            hi=x
        else:
            if b>=0: return None
            lo=x
    # direction positive on lo and hi: perp(lo) ccw + perp(hi) cw
    s=(-lo[1]+hi[1], lo[0]-hi[0])
    if cr(lo,hi)==0: s=lo
    L=[s[0]*x+s[1]*y for x,y in zip(*N)]
    assert all(dot(L,o)>0 for o in O) and all(dot(L,t)==0 for t in T)
    return L
def allm(A,B,X):
    V=A+B+X; na,nb=len(A),len(B); R=[]
    for i,j,k in itertools.product(range(na),range(nb),range(len(X))):
        ids={i,na+j,na+nb+k}
        L=member([A[i],B[j],X[k]],[v for z,v in enumerate(V) if z not in ids])
        if L: R.append(((i,j,k),L))
    return R
def cyc(R,A,B,X):
    # facet functional of a member on v-space: alpha p+beta q+w ; order the rays v
    ell=[]
    for (i,j,k),L in R:
        a,b,x=A[i],B[j],X[k]; D=a[0]*b[1]-a[1]*b[0]
        al=(-x[0]*b[1]+x[1]*b[0])/D; be=(-a[0]*x[1]+a[1]*x[0])/D
        assert al>0 and be>0
        ell.append([al*a[z]+be*b[z]+x[z] for z in (2,3,4)])
    vs=[L[2:] for _,L in R]
    for s,e in enumerate(ell):
        for t,v in enumerate(vs): assert (dot(e,v)==0)==(s==t) and dot(e,v)>=0   # one facet each, convex position
    if len(R)<3: return list(range(len(R)))
    S=[sum(e[z] for e in ell) for z in range(3)]
    P=[[c/dot(S,v) for c in v] for v in vs]
    c=[sum(p[z] for p in P)/len(P) for z in range(3)]
    det=lambda a,b,c:a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    ref=P[0]
    def half(p):
        d=det(c,ref,p); return 0 if (p is ref or d>0 or (d==0 and dot([x-y for x,y in zip(p,c)],[x-y for x,y in zip(ref,c)])>0)) else 1
    def cmp(s,t):
        if half(P[s])!=half(P[t]): return half(P[s])-half(P[t])
        d=det(c,P[s],P[t]); return -1 if d>0 else (1 if d<0 else 0)
    return sorted(range(len(P)),key=functools.cmp_to_key(cmp))
def alt(seq):  # longest cyclic alternation u,v,u,v.. over pairs (number of changes)
    best=0
    for u,v in itertools.combinations(sorted(set(seq)),2):
        s=[z for z in seq if z in(u,v)]
        best=max(best,sum(s[i]!=s[i-1] for i in range(len(s))))
    return best
def maxlin(R):
    import numpy as np
    from scipy.optimize import milp,LinearConstraint,Bounds
    rows={}
    for m,((i,j,k),_) in enumerate(R):
        for key in(('ab',i,j),('ax',i,k),('bx',j,k)): rows.setdefault(key,[]).append(m)
    M=np.zeros((len(rows),len(R)))
    for r,l in enumerate(rows.values()): M[r,l]=1
    s=milp(-np.ones(len(R)),constraints=LinearConstraint(M,-np.inf,1),integrality=np.ones(len(R)),bounds=Bounds(0,1),options=dict(time_limit=20))
    return round(-s.fun)
def r(d=40): return F(random.randint(-d,d),d)
def rnd(n,mode,eps=F(1,3)):
    # mode: set of groups whose first two coordinates are free
    def vec(z):   # random p near a paraboloid so that many are extreme
        x,y=2*r(60),2*r(60); return [ (x*x+y*y)/2+r(200)/20, x, y]
    A=[[F(1),(eps*r() if 'a' in mode else F(0))]+vec(0) for _ in range(n)]
    B=[[(eps*r() if 'b' in mode else F(0)),F(1)]+vec(0) for _ in range(n)]
    X=[[F(-1),-(1+(eps*r() if 'x' in mode else 0))]+[c+(1 if z==0 else 0) for z,c in enumerate(vec(0))] for _ in range(n)]
    return A,B,X
if __name__=='__main__':
    random.seed(1)
    for mode in ('','a','b','x','ax','ab','abx'):
        res=[]
        for n,reps in ((4,25),(6,14),(8,7)):
            mx=0;al=[0,0,0];big=0;cnt=0
            for _ in range(reps):
                A,B,X=rnd(n,mode); R=allm(A,B,X)
                if len(R)<3: continue
                cnt+=1;o=cyc(R,A,B,X); big=max(big,len(R)); mx=max(mx,maxlin(R))
                for g in range(3): al[g]=max(al[g],alt([R[z][0][g] for z in o]))
            res.append((n,cnt,'members',big,'maxlin',mx,'alternation a,b,x',al))
        print('free:',mode or 'none',*res,sep='\n   ',flush=True)
