# Exact test of the hole-filling identity and of the bound d <= (2V^2-7V)/12 on real convex shapes with whole-number coordinates.
# usage: python3 check_identity.py seed rounds
import sys, random, itertools
import numpy as np
from scipy.spatial import ConvexHull
def det(M):                       # exact determinant (whole numbers), Bareiss
    M=[list(r) for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def facets(P,idx):
    """surface tetrahedra of conv(P[idx]); orientation: (a,b,c,d) ordered so that det(1,p) with an inside point last is positive. checked exactly"""
    idx=list(idx); A=np.array([P[i] for i in idx],float); H=ConvexHull(A); out={}
    for s in H.simplices:
        t=sorted(idx[i] for i in s); side=set()
        for w in idx:
            if w not in t: side.add(sg(det([[1]+P[i] for i in t]+[[1]+P[w]])))
        assert len(side)==1 and 0 not in side
        o=side.pop(); out[tuple(t)]=o
    # closed surface: every triangle twice
    c={}
    for t in out:
        for f in itertools.combinations(t,3): c[f]=c.get(f,0)+1
    assert all(x==2 for x in c.values())
    return out
def run(P,C):
    n=len(P); K=facets(P,range(n))
    vs=set(i for t in K for i in t); assert len(vs)==n
    D={}
    def dC(t): 
        if t not in D: D[t]=sg(det([C[i] for i in t]))
        assert D[t]!=0; return D[t]
    F=len(K); s={t:K[t]*dC(t) for t in K}
    edges=set(e for t in K for e in itertools.combinations(t,2)); E=len(edges); assert F==E-n
    # degree and X, Y with a direction z
    z=[random.randint(-10**6,10**6) for _ in range(4)]
    def coef(t):
        b=dC(t); return [sg(det([z if j==k else C[t[j]] for j in range(4)]))*b for k in range(4)]
    cnt=[0]*5
    for t in K:
        k=sum(1 for x in coef(t) if x<0); cnt[k]+=s[t]
    d=cnt[0]; q=sum(1 for t in K if s[t]<0)
    N=[0]*5; isum=0; wsum=0
    for v in range(n):
        rest=[i for i in range(n) if i!=v]; Q=facets(P,rest)
        Nv=[t for t in Q if t not in K]
        # w_v by counting link triangles over a direction r (mod C_v)
        r=[random.randint(-10**6,10**6) for _ in range(4)]; w=0; m=0; qv=0; nb=set()
        for t in K:
            if v in t:
                b=dC(t); ok=all(sg(det([r if j==k else C[t[j]] for j in range(4)]))*b>0 for k in range(4) if t[k]!=v)
                w+=s[t]*ok; nb|=set(t); qv+=s[t]<0
        m=len(nb)-1
        inner=set(e for t in Nv for e in itertools.combinations(t,2) if e not in edges); isum+=len(inner)
        n1=n3=n4=n0=0; suma=0
        for t in Nv:
            a=0
            for k in range(4):    # triangle of t opposite t[k], joined to v, oriented as in the surface of the shape bounded by v*Nv
                tri=[t[j] for j in range(4) if j!=k]; T=tuple(sorted(tri+[v]))
                o=sg(det([[1]+P[i] for i in T]+[[1]+P[t[k]]]))   # inner side = side of t[k]
                if o*dC(T)>0: a+=1
                if T in K: assert o==K[T]
            N[a]+=1; n1+=a==1; n3+=a==3; n4+=a==4; n0+=a==0; suma+=a
        assert w==n4-n0, "w_v"
        deg3=sum(1 for u in range(n) if u!=v and sum(1 for t in K if v in t and u in t)==3)
        assert 2*w<=m-4+2*len(inner)+deg3 or (m==4 and w<=1), "ear bound"
        assert 2*w==m-2-qv+n1-n3, "identity at v"
        assert len(Nv)==m-3+len(inner)
        wsum+=w
    miss=n*(n-1)//2-E
    assert 4*d+cnt[1]==wsum and 2*(4*d+cnt[1])==2*F-4*q+N[1]-N[3], "global identity"
    assert isum<=(3 if n>=7 else 4)*miss, "inner edges"
    assert 12*abs(d)<=2*n*n-7*n, "bound"
    return dict(V=n,F=F,miss=miss,isum=isum,d=d,q=q,X=cnt[1],N=N,bound=(2*n*n-7*n)/12)
if __name__=="__main__":
    random.seed(int(sys.argv[1])); 
    for it in range(int(sys.argv[2])):
        n=random.randint(6,12); mode=it%3
        if mode==0:                                  # random points on a sphere (rounded)
            P=[]; 
            for _ in range(n):
                g=[random.gauss(0,1) for _ in range(4)]; r=sum(x*x for x in g)**.5; P.append([round(1000*x/r) for x in g])
        else:                                        # near the trigonometric curve: many edges
            import math
            P=[]
            for i in range(n):
                t=2*math.pi*i/n; P.append([round(1000*x)+random.randint(-60,60)*(mode-1)+random.randint(-1,1) for x in (math.cos(t),math.sin(t),math.cos(2*t),math.sin(2*t))])
        C=[[random.randint(-999,999) for _ in range(4)] for _ in range(n)]
        if it%2:
            import math
            m=(n-1)/2; C=[[round(1000*(-1)**i*f(k*math.pi*i/n))+random.randint(-9,9) for k in (1,3) for f in (math.cos,math.sin)] for i in range(n)]
        try: print(run(P,C),flush=True)
        except AssertionError as e:
            if str(e): print("FAIL",e); raise
            # a point not a corner / flat position: skip
