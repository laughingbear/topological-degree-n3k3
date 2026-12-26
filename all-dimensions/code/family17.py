# Theorem L check: K0={a,b}*boundary C(M,4); subdivide triangles {short edge, hub}. exact degree with integer vectors.
import math,random,itertools,sys
from exact import det,sgn
def perm_sign(p):
    s=1;p=list(p)
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i];p[i],p[j]=p[j],p[i];s=-s
    return s
def build(m,dbl,eps=1e-3,scale=10**7):
    """m odd, dbl = set of base vertices that are doubled. returns oriented facets, vectors"""
    lab=[];y=[]
    for i in range(m):
        yi=2*math.pi*((m+1)//2)*i/m
        lab.append((i,0));y.append(yi)
        if i in dbl: lab.append((i,1));y.append(yi+eps)
    M=len(lab);C=[[math.cos(t),math.sin(t),math.cos(3*t),math.sin(3*t),0.0] for t in y]
    a,b=M,M+1;C.append([0,0,0,0,1.0]);C.append([0,0,0,0,-1.0])
    # oriented facets of C(M,4): tuple (i,i+1,j,j+1) positive (Paper 1, proof of Thm 6.1)
    fac=[]
    for i in range(M):
        for j in range(i+1,M):
            f=(i,(i+1)%M,j,(j+1)%M)
            if len(set(f))==4:
                fac.append((a,)+f);fac.append((b,f[1],f[0])+f[2:])
    sh=[(k,k+1) for k in range(M) if lab[k][1]==0 and k+1<M and lab[k+1]==(lab[k][0],1)]
    gains=[]
    for h in (a,b):
        for (k,l) in sh:
            t={k,l,h};w=len(C);C.append([-(C[k][r]+C[l][r]+C[h][r]) for r in range(5)])
            new=[];L=0
            for f in fac:
                if t<=set(f):
                    L+=1
                    for x in (k,l,h): new.append(tuple(w if z==x else z for z in f))
                else: new.append(f)
            fac=new
    rnd=random.Random(1)
    CI=[[int(round(scale*(c+1e-5*rnd.uniform(-1,1)))) for c in v] for v in C]
    return fac,CI
def degree(fac,C,u):
    d=0;p=q=0
    for f in fac:
        A=[C[i] for i in f];D=det(A)
        if D==0: return None
        s=sgn(D);p+=s>0;q+=s<0;ok=True
        for r in range(5):
            B=list(A);B[r]=u
            if sgn(det(B))!=s: ok=False;break
        d+=s*ok
    return d,p,q
if __name__=='__main__':
    bad=0
    for m in (5,7,9,11,13):
        for n in range(0,m+1,1 if m<9 else 3):
            dbl=set(random.Random(m*100+n).sample(range(m),n));fac,C=build(m,dbl);V=len(C)
            # closedness
            from collections import Counter
            c=Counter(tuple(sorted(r)) for f in fac for r in itertools.combinations(f,4));assert set(c.values())=={2} and len(set(map(frozenset,fac)))==len(fac)
            assert V==m+3*n+2 and (len(fac)<=(V-3)*(V-4))
            rs=random.Random(7);ds=[degree(fac,C,[rs.randint(-10**7,10**7) for _ in range(5)]) for _ in range(3)]
            pred=(m-1)*(m-3)//8+n*(m-3)+n*(n-1)
            ok=all(abs(x[0])==pred for x in ds) and len({x[0] for x in ds})==1;bad+=not ok
            print(m,n,'V',V,'F',len(fac),ds,'pred',pred,'OK' if ok else 'BAD')
    print('bad',bad)
