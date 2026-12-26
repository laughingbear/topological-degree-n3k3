# B510 own exact test: members of random configurations with negative hubs; pattern and count checks
import random,sys
from fractions import Fraction as F
from itertools import combinations
def null(rows):           # null space, exact
    M=[[F(c) for c in r] for r in rows]; n=len(M[0]); piv=[]; r=0
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; d=M[r][c]; M[r]=[z/d for z in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: d=M[i][c]; M[i]=[y-d*z for y,z in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    out=[]
    for f in [c for c in range(n) if c not in piv]:
        v=[F(0)]*n; v[f]=F(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        out.append(v)
    return out
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def member(tr,oth):       # point L with L=0 on tr, >0 on oth, or None
    N=null(tr)
    if len(N)!=2: return None
    H=[(dot(N[0],o),dot(N[1],o)) for o in oth]
    if any(h==(0,0) for h in H): return None
    # open cone in the plane: extreme rays are perpendiculars of H
    R=[]
    for h in H:
        for s in(1,-1):
            r=(-s*h[1],s*h[0])
            if all(dot(r,k)>=0 for k in H): R.append(r)
    if not R: return None
    r=(sum(a for a,_ in R),sum(b for _,b in R))
    if not all(dot(r,k)>0 for k in H):
        return None if len(H)>1 else None
    return [r[0]*x+r[1]*y for x,y in zip(*N)]
def members(A,B,X):
    V=[('a',i,v) for i,v in enumerate(A)]+[('b',i,v) for i,v in enumerate(B)]+[('x',i,v) for i,v in enumerate(X)]
    out=[]
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            for k,x in enumerate(X):
                L=member([a,b,x],[v for g,q,v in V if (g,q) not in(('a',i),('b',j),('x',k))])
                if L: out.append(((i,j,k),L[2:]))
    return out
def cyc(ms,A,B,X):  # section <s,v>=1, s = sum of the facet functionals l of all members; > 0 on every member if there are >= 3
    import math
    from functools import cmp_to_key
    s=[F(0)]*3
    for (i,j,k),_ in ms:
        a,b,x=A[i],B[j],X[k]; D=a[0]*b[1]-a[1]*b[0]
        al=(-x[0]*b[1]+x[1]*b[0])/D; be=(-a[0]*x[1]+a[1]*x[0])/D; assert al>0 and be>0
        l=[al*a[c]+be*b[c]+x[c] for c in range(2,5)]
        for (t,v) in ms: assert (dot(l,v)==0) if t==(i,j,k) else (dot(l,v)>0)   # Lemma 1, exact
        n=max(abs(z) for z in l); s=[p+z/n for p,z in zip(s,l)]
    pts=[]
    d=max(range(3),key=lambda c:abs(s[c])); oth=[c for c in range(3) if c!=d]
    for m in ms:
        h=dot(s,m[1]); assert h>0; pts.append((m[1][oth[0]]/h,m[1][oth[1]]/h,m))
    cx=sum(p[0] for p in pts)/len(pts); cy=sum(p[1] for p in pts)/len(pts)
    half=lambda p:0 if (p[1]-cy>0 or (p[1]==cy and p[0]>cx)) else 1
    def cmp(p,q):
        if half(p)!=half(q): return half(p)-half(q)
        z=(p[0]-cx)*(q[1]-cy)-(p[1]-cy)*(q[0]-cx); return -1 if z>0 else 1 if z<0 else 0
    pts.sort(key=cmp_to_key(cmp))
    for i in range(len(pts)):   # strictly convex position, exact
        p,q,r=pts[i-2],pts[i-1],pts[i]; assert (q[0]-p[0])*(r[1]-q[1])-(q[1]-p[1])*(r[0]-q[0])>0
    return [p[2] for p in pts]
def uvuv(w):
    w=[c for i,c in enumerate(w) if c!=w[i-1]] 
    for u,v in combinations(set(w),2):
        z=[c for c in w if c in(u,v)]; z=[c for i,c in enumerate(z) if c!=z[i-1]]
        if len(z)>=4: return True
    return False
def maxfam(T):  # exact largest family (branch and bound)
    T=[t for t,_ in T]; best=[0]
    def ok(s,t): return sum(p==q for p,q in zip(s,t))<=1
    def go(c,k):
        if k+len(c)<=best[0]: return
        if not c: best[0]=k; return
        go([t for t in c[1:] if ok(t,c[0])],k+1); go(c[1:],k)
    go(T,0); return best[0]
if __name__=='__main__':
    random.seed(510); r=lambda m=30:random.randint(-m,m); bent=0; tot=0; mx={}
    for run in range(260):
        n=random.choice([3,4,5,6]); kind=run%3
        rr=lambda:F(r(),200)
        def sp(sg):
            import math
            x,y=r(),r(); return [F(20)+F(r(),10) if 1 else 0,F(x),F(y)] if run%2 else [F(x*x+y*y,30)+F(random.randint(0,9),10),F(x),F(y)]
        if kind==0:   A=[[F(1),rr()]+sp(1) for _ in range(n)];B=[[F(0),F(1)]+sp(1) for _ in range(n)];X=[[F(-1),F(-1)]+sp(1) for _ in range(n)];S=(1,2)
        elif kind==1: A=[[F(1),F(0)]+sp(1) for _ in range(n)];B=[[F(0),F(1)]+sp(1) for _ in range(n)];X=[[F(-1),-F(random.randint(1,40),10)]+sp(1) for _ in range(n)];S=(0,1)
        else:         A=[[F(1),F(0)]+sp(1) for _ in range(n)];B=[[F(0),F(1)]+sp(1) for _ in range(n)];X=[[F(-1),F(-1)]+sp(1) for _ in range(n)];S=(0,1,2)
        ms=members(A,B,X); tot+=len(ms)
        if len(ms)>=3:
            o=cyc(ms,A,B,X)
            for s in S: assert not uvuv([m[0][s] for m in o]),('PATTERN',run)
            bent+=any(uvuv([m[0][s] for m in o]) for s in range(3) if s not in S)
        f=maxfam(ms) if len(ms)<60 else 0
        assert f<=(3*n-3 if kind==2 else 4*n-4),('COUNT',run,f)
        mx[(kind,n)]=max(mx.get((kind,n),0),f)
    print('random runs ok; members',tot,'bent label with uvuv in',bent,'runs; largest family (kind,n):',sorted(mx.items()))
    # B509 example
    def u(k,N):   # rational point near angle
        import math
        t=F(math.tan(math.pi*(k/N-.5)+1e-3)).limit_denominator(1000); return ((1-t*t)/(1+t*t),2*t/(1+t*t))
    for m in(4,6,8):
        B=[[F(0),F(1),F(1),-u(2*j,2*m)[0],-u(2*j,2*m)[1]] for j in range(m)]
        X=[[F(-1),F(-1),F(1),-u(2*j+1,2*m)[0],-u(2*j+1,2*m)[1]] for j in range(m)]
        A=[[F(1),F(0),F(0),F(0),F(0)],[F(1),F(1,10),F(0),F(0),F(0)]]
        ms=cyc(members(A,B,X),A,B,X); w=[q[0][0] for q in ms]
        print('m',m,'members',len(ms),'changes of a-label',sum(w[i]!=w[i-1] for i in range(len(w))),'b,x free of uvuv',not uvuv([q[0][1] for q in ms]),not uvuv([q[0][2] for q in ms]))
    for n in(2,4,6):  # T7 example, R^6
        ok=all((i*i+i1*i1-2*i*i1==(i-i1)**2) for i in range(n) for i1 in range(n)) and all(-i*i-j*j+k*k+2*k*(i+j)+i*i+j*j+(i+j)**2==(k+i+j)**2 for i in range(n) for j in range(n) for k in range(-2*n,1))
        print('T7',n,ok)
