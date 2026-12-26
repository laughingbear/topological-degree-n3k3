# exact arithmetic (Fractions/ints): shapeDegree of Lean, evaluated literally on cyclic shapes, and
# an INDEPENDENT degree via count of preimages without orientation formula: orientation propagated across triangles.
import itertools as I, random
from fractions import Fraction as F
def det(M):
    M=[[F(x) for x in r] for r in M]; n=len(M); d=F(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
sg=lambda x:(x>0)-(x<0)
def facets(X):
    out=[]
    for T in I.combinations(range(len(X)),4):
        s={sg(det([X[i] for i in T]+[X[j]])) for j in range(len(X)) if j not in T}
        assert 0 not in s       # Config.indep for 5-sets
        if len(s)==1: out.append(T)
    return out
def cov(M,z):
    d=det(M)
    c=[det(M[:i]+[z]+M[i+1:]) for i in range(4)]
    if d==0 or 0 in c: return None    # not Reg
    return sg(d) if all(x/d>0 for x in c) else 0
def degree(X,Fs,C,z):
    w=[sum(x[k] for x in X) for k in range(5)]
    s=0
    for T in Fs:
        c=cov([C[i] for i in T],z)
        if c is None: return None
        s+=sg(det([X[i] for i in T]+[w]))*c
    return s
def prop_orient(Fs):
    # orientation from gluing alone (no geometry): sign of increasing order
    o={Fs[0]:1}; st=[Fs[0]]
    while st:
        T=st.pop()
        for k in range(4):
            tri=T[:k]+T[k+1:]
            nb=[U for U in Fs if U!=T and set(tri)<=set(U)]; assert len(nb)==1
            U=nb[0]; l=[i for i in range(4) if U[i] not in tri][0]
            v=-o[T]*(-1)**(k+l)
            if U in o: assert o[U]==v
            else: o[U]=v; st.append(U)
    assert len(o)==len(Fs); return o
random.seed(1)
def run(V,X,name,trials=40,zs=12):
    Fs=facets(X); E={e for T in Fs for e in I.combinations(T,2)}
    full=len(E)==V*(V-1)//2
    o=prop_orient(Fs); w=[sum(x[k] for x in X) for k in range(5)]
    r={sg(det([X[i] for i in T]+[w]))*o[T] for T in Fs}; assert len(r)==1
    seen={}
    for t in range(trials):
        C=[[random.randint(-50,50) for _ in range(4)] for _ in range(V)]
        ds=set()
        while len(ds)==0 or zs2<zs:
            if not ds: zs2=0
            d=degree(X,Fs,C,[random.randint(-10**4,10**4) for _ in range(4)])
            zs2+=1
            if d is not None: ds.add(d)
        assert len(ds)==1,(name,ds); d=ds.pop(); seen[abs(d)]=seen.get(abs(d),0)+1
    print(name,'V',V,'facets',len(Fs),'V(V-3)/2',V*(V-3)//2,'all edges',full,'|deg| histogram',dict(sorted(seen.items())),'bound V^2/6=%.2f'%(V*V/6),flush=True)
    return Fs
def alt(V):  # map with large degree: signs alternate
    return [[(-1)**i*i**k for k in range(4)] for i in range(V)]
for V in (6,7,8,9):
    X=[[i**k for k in range(5)] for i in range(V)]
    Fs=run(V,X,'cyclic',trials=25)
    C=alt(V); D=set()
    for _ in range(30):
        d=degree(X,Fs,C,[random.randint(-10**4,10**4) for _ in range(4)])
        if d is not None: D.add(d)
    print('   alternating curve map (-1)^i(1,i,i^2,i^3): degree',D,' bound (2V^2-7V)/12 =%.2f'%((2*V*V-7*V)/12))
# identity-like: boundary projected from an inner point: degree +-1
V=7; X=[[i**k for k in range(5)] for i in range(V)]; Fs=facets(X)
c=[F(sum(x[k] for x in X),V) for k in range(5)]
C=[[X[i][k]-c[k]*X[i][0]/c[0] for k in range(1,5)] for i in range(V)]
print('radial projection from centre:',{degree(X,Fs,C,[random.randint(-10**4,10**4) for _ in range(4)]) for _ in range(30)}-{None})
# translated + scaled lift, points not of height 1: same facets, same degree
X2=[[m*y for y in x] for x in X for m in [random.randint(1,9)]]
print('scaled corner vectors: same facets',facets(X2)==Fs)
# degenerate: nonspecial map, 5 corners with same image -> General fails
print('constant map gives', degree(X,Fs,[[1,0,0,0]]*V,[1,2,3,4]),'(None = not in General)')
