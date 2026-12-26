# Exact checks of proofs written for this draft (sections 3.6, 5, 10.3, 14). Whole numbers and fractions only.
import random
from itertools import combinations
from fractions import Fraction as Fr
def det(m):
    m=[[Fr(x) for x in r] for r in m];n=len(m);d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if m[r][i]!=0),None)
        if p is None:return 0
        if p!=i:m[i],m[p]=m[p],m[i];d=-d
        d*=m[i][i]
        for r in range(i+1,n):
            f=m[r][i]/m[i][i]
            if f:m[r]=[a-f*b for a,b in zip(m[r],m[i])]
    return d
sg=lambda x:(x>0)-(x<0)
class S:
    def __init__(s,P,C):
        s.P,s.C,s.n=P,C,len(P)
        s.chi={q:sg(det([[1]+P[i] for i in q])) for q in combinations(range(s.n),5)}
        s.phi={q:sg(det([C[i] for i in q])) for q in combinations(range(s.n),4)}
        assert 0 not in s.chi.values() and 0 not in s.phi.values()
    def ch(s,t,j):
        q=tuple(sorted(t+(j,)));k=q.index(j);return s.chi[q]*(-1)**k   # orientation of (j,t)
    def facets(s,V):
        out={}
        for t in combinations(V,4):
            a={s.ch(t,j) for j in V if j not in t}
            if len(a)==1: out[t]=a.pop()*s.phi[t]*1   # inner side sign * phi = sign of t (one fixed convention)
        return out
    def deg(s,Fs,u):
        d=0
        for t,e in Fs.items():
            M=[s.C[i] for i in t];D=sg(det(M))
            if all(sg(det(M[:k]+[u]+M[k+1:]))==D for k in range(4)): d+=e
        return d
def gen(): return [random.randint(-10**6,10**6) for _ in range(4)]
bad=0;cnt=0;negl=0
def test(P,C):
    global bad,cnt
    s=S(P,C);V=tuple(range(s.n));n=s.n
    K=s.facets(V);E={e for t in K for e in combinations(t,2)}
    if len(E)!=n*(n-1)//2 or n<7: return False
    u=gen();d=s.deg(K,u);q=sum(e<0 for e in K.values())
    sumd=0;w=[];cost=[]
    k={e:sum(set(e)<=set(t) for t in K) for e in E}
    inner={}
    B=0
    for v in V:
        R=tuple(x for x in V if x!=v);Q=s.facets(R);N=[t for t in Q if t not in K]
        lam={}
        for T in N:
            X=tuple(sorted(T+(v,)));l={}
            fs=s.facets(X); 
            for x in X: l[x]=fs[tuple(y for y in X if y!=x)]
            lam[T]=l
        a={T:sum(lam[T][x]>0 for x in T) for T in N}
        c={T:(a[T]==4)-(a[T]==0) for T in N}
        de={T:[2,0,1,2,0][a[T]] for T in N}
        wv=sum(c.values());qv=sum(1 for t in K if v in t and K[t]<0)
        ok=3*wv==2*n-7-qv-sum(de.values())
        cv=d-s.deg(Q,u)
        xv=sum(a[T]==4 and lam[T][v]<0 for T in N);yv=sum(a[T]==0 and lam[T][v]>0 for T in N)
        ok&= cv==wv-xv+yv and 3*cv<=2*n-7+yv
        # tree
        tri={}
        for T in N:
            for f in combinations(T,3): tri.setdefault(f,[]).append(T)
        inn=[f for f in tri if len(tri[f])==2]
        for f in inn: inner[f]=inner.get(f,0)+1
        best=None
        for m in range(1<<len(inn)):
            nT=dict.fromkeys(N,0)
            for i,f in enumerate(inn): nT[tri[f][m>>i&1]]+=1
            z=sum([0,2,1,0,2][x] for x in nT.values())
            best=z if best is None else min(best,z)
        lv=sum(1 for e in E if v in e and k[e]==3)
        ok&= sum(de.values())+qv>=best and 2*best>=n+1-3*lv and len(inn)==n-5
        B+=best;sumd+=sum(de.values());w.append(wv)
        cnt+=1;bad+=not ok
    E3=sum(x==3 for x in k.values())
    link3={tuple(sorted(set(x for t in K if set(e)<=set(t) for x in t)-set(e))) for e in E if k[e]==3}
    ok= n*(n-5)==2*E3+sum(v==1 for v in inner.values()) and max(inner.values())<=2 and {f for f in inner if inner[f]==2}==link3
    A1=sum(w)-4*d;D=Fr(2*A1+q,2)
    ok&= 12*d==2*n*n-7*n-Fr(5*q,2)-3*D-sumd and 12*abs(d)<=2*n*n-7*n-Fr(5*B,8)
    # 3.6
    pe={e:sum(set(e)<=set(t) and K[t]>0 for t in K) for e in E}
    if d>=0: ok&= 4*d<=len(K)-n+Fr(sum(x%2 for x in pe.values()),2)-Fr(q,2)
    bad+=not ok;types.append((n,E3,sum(x!=4 for x in k.values()),abs(d),q));return True
random.seed(5)
shapes=0;types=[]
def nbr(n):
    # neighbourly shapes: moment curve start, then random points kept when all pairs stay joined
    t=sorted(random.sample(range(-30,30),n));return [[x,x**2,x**3,x**4] for x in t]
for n in (7,8,9,10):
    for r in range(16):
        P=nbr(n)
        # move points far while all pairs stay joined (gives non-cyclic shapes from n=8 on)
        for _ in range(3):
            i=random.randrange(n);j=random.randrange(n)
            if i==j: continue
            Q=[p[:] for p in P];l=Fr(random.randint(1,40),100)
            Q[i]=[a+l*(b-a)+Fr(random.randint(-99,99),50) for a,b in zip(P[i],P[j])]
            try:
                s=S(Q,[gen() for _ in Q]);K=s.facets(tuple(range(n)))
                if len({e for f in K for e in combinations(f,2)})==n*(n-1)//2: P=Q
            except AssertionError: pass
        C=[gen() for _ in P] if r%2 else [[(-1)**i*x+random.randint(-3,3) for x in (1000,1000*i,1000*i*i,1000*i**3)] for i in range(n)]
        try: shapes+=test(P,C)
        except AssertionError: pass
print("(corners, E3, beta, |d|, q):",sorted(set(types)))
print("maps",shapes,"corners",cnt,"failures",bad)
# joins: product of winding numbers, images e^{2 pi i w j/n}, w=(n-1)/2 (rational points near the circle, exact count)
import math
for n in (3,5,7,9):
    w=(n-1)//2;p=[[round(10**6*math.cos(2*math.pi*w*j/n)),round(10**6*math.sin(2*math.pi*w*j/n))] for j in range(n)]
    u=gen();c=[0,0]
    for h in (0,1):
        x=u[2*h:2*h+2]
        for j in range(n):
            a,b=p[j],p[(j+1)%n];D=sg(a[0]*b[1]-a[1]*b[0])
            if sg(x[0]*b[1]-x[1]*b[0])==D and sg(a[0]*x[1]-a[1]*x[0])==D: c[h]+=D
    print("join",n,"degree",c[0]*c[1],"expected",(2*n-2)**2//16)
