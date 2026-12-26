# own exact realisations: float search in 4 parameters, then big-integer check of every facet against every corner
import numpy as np, sys, math
from comb import S
def pts(V,p):
    k=V//2;h=2*math.pi/k;s,a,b,c=p;P=np.zeros((V,5));j=np.arange(k)
    P[:,0]=1
    for r in(1,2):
        x=r*h; z=np.exp(1j*r*j*h); f=np.exp(-a*x*x+c*x**4+1j*(s*x-b*x**3))
        for o,q in((0,z),(1,z*f)): P[2*j+o,2*r-1]=q.real;P[2*j+o,2*r]=q.imag
    return P
def setup(V,m):
    # rule label x -> x+1 ; odd = q
    L=[tuple(sorted((x+1)%V for x in f)) for f in S(V,m)]
    reps={}
    for f in L:
        c=min(tuple(sorted((y-(x-x%2))%V for y in f)) for x in f); reps[c]=1
    R=[(f,l) for f in reps for l in range(V) if l not in f]
    F=np.array([f+(l,) for f,l in R]); idx=np.array([list(reps).index(f) for f,l in R]); 
    N=np.ones(len(F))
    for i in range(5):
        for j in range(i): N*=2*np.sin(np.pi*(F[:,i]-F[:,j])/V)   # signed: sorted order positive
    return L,F,idx,N
def margin(V,p,F,idx,N,sg=None):
    P=pts(V,p); d=np.linalg.det(P[F])/abs(N)
    n=idx.max()+1; s=np.sign(np.bincount(idx,weights=np.sign(d)*1.0,minlength=n)); s[s==0]=1
    return (d*s[idx]).min()
def opt(V,m,p0,it=6000,seed=1):
    L,F,idx,N=setup(V,m); rng=np.random.default_rng(seed); p=np.array(p0);b=margin(V,p,F,idx,N);st=.2
    for i in range(it):
        q=p*(1+st*rng.normal(size=4)*(rng.random(4)<.6)); v=margin(V,q,F,idx,N)
        if v>b: p,b=q,v; st*=1.3
        else: st=max(st*.97,1e-5)
        if st<=1.01e-5: st=.1
    return L,p,b
def exact(V,L,p,D=10**14):
    P=[[int(round(x*D)) for x in r] for r in pts(V,p).tolist()]
    for r in P: r[0]=D
    from itertools import combinations
    def det3(M): return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
    def det4(M): return sum((-1)**c*M[0][c]*det3([[r[x] for x in range(4) if x!=c] for r in M[1:]]) for c in range(4))
    for f in L:
        M=[P[i] for i in f]; n=[(-1)**c*det4([[r[x] for x in range(5) if x!=c] for r in M]) for c in range(5)]
        v=[sum(x*y for x,y in zip(n,P[l])) for l in range(V) if l not in f]
        if not(all(x>0 for x in v) or all(x<0 for x in v)): return False
    return True
if __name__=="__main__":
    p=(.2494,.0756,-.0135,-.0319)
    for V in (60,50,40,36,32,30,28,26,24,22):
        L,p2,b=opt(V,V-9,p,it=2500)
        if b>0: p=p2
        print(V,V-9,'margin',b,'par',[float('%.5g'%x) for x in p2],'EXACT',exact(V,L,p2) if b>0 else None,flush=True)
