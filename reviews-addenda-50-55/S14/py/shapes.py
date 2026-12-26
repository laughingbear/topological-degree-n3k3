# Own exact program (whole numbers): facets, edge numbers and degree of a vertex map, straight from the plain definitions.
import itertools,random,sys
def det(m):
    m=[list(r) for r in m]; n=len(m); s=1; prev=1
    for k in range(n-1):
        if m[k][k]==0:
            for i in range(k+1,n):
                if m[i][k]!=0: m[k],m[i]=m[i],m[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): m[i][j]=(m[i][j]*m[k][k]-m[i][k]*m[k][j])//prev
        prev=m[k][k]
    return s*m[-1][-1]
sg=lambda x:(x>0)-(x<0)
def facets(P):
    n=len(P); out=[]
    for t in itertools.combinations(range(n),4):
        s={sg(det([P[i] for i in t]+[P[j]])) for j in range(n) if j not in t}
        if 0 in s: return None
        if len(s)==1: out.append((t,s.pop()))     # sign = side of the shape: orientation of t
    return out
def config(P): return all(det([P[i] for i in f]) for f in itertools.combinations(range(len(P)),5))
def numbers(P,F):
    n=len(P); deg={}
    for t,_ in F:
        for e in itertools.combinations(t,2): deg[e]=deg.get(e,0)+1
    c=lambda f:sum(1 for d in deg.values() if f(d))
    return dict(V=n,F=len(F),E=len(deg),M=n*(n-1)//2-len(deg),E3=c(lambda d:d==3),E4=c(lambda d:d==4),E6=c(lambda d:d==6),Odd=c(lambda d:d%2==1),hall=len({v for t,_ in F for v in t})==n)
def degree(F,C,z):
    d=0
    for t,o in F:
        M=[C[i] for i in t]; D=det(M)
        if D==0: return None
        ok=True
        for k in range(4):
            N=list(M); N[k]=z; x=det(N)
            if x==0: return None
            if sg(x)!=sg(D): ok=False
        if ok: d+=o*sg(D)
    return d
def bounds(N):
    V,M,E3,E4,O,E6=N['V'],N['M'],N['E3'],N['E4'],N['Odd'],N['E6']
    b=[(12,2*V*V-7*V-M),(64,9*V*V-39*V+18*M+10*E3),(64,9*V*V-39*V+18*M+5*O),(32,5*V*V-19*V-4*M+O),(144,24*V*V-84*V-12*M-5*E4),(192,32*V*V-112*V+14*M-10*E4)]
    return b
