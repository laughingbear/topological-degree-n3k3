import numpy as np, itertools, sys
from fractions import Fraction
def facets(V):
    return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i and len({i,(i+1)%V,j,(j+1)%V})==4]
def det(M):
    return round(np.linalg.det(np.array(M,dtype=float)))
def idet(M):
    # exact integer determinant 4x4
    M=[[Fraction(x) for x in r] for r in M]; n=4; d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
def profile(C,u=None,exact=True):
    V=len(C); F=facets(V); D=idet if exact else (lambda M: np.linalg.det(np.array(M,dtype=float)))
    if u is None: u=[1009,-733,517,271]
    n=[0]*5; w=[0]*V; p=q=0
    for G in F:
        B=[C[g] for g in G]; d=D(B); s=1 if d>0 else -1
        if s>0: p+=1
        else: q+=1
        co=[]
        for t in range(4):
            Bt=list(B); Bt[t]=u; co.append(D(Bt)/d)
        k=sum(1 for c in co if c<0); n[k]+=s
        for t in range(4):
            if all(co[r]>0 for r in range(4) if r!=t): w[G[t]]+=s
    return dict(V=V,F=len(F),p=p,q=q,n=n,w=w,sumw=sum(w),b=(V-3)//2)
if __name__=="__main__":
    import json
    maps=json.load(open(sys.argv[1]))
    for name,C in maps.items():
        r=profile(C); r2=profile(C,u=[-311,907,-455,613])
        assert r['n']==r2['n'] and r['w']==r2['w'],(name,r,r2)
        print(name,r)
