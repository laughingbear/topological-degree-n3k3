# Theorem C, Prop D, joins/suspensions for A1: own build, exact integer arithmetic
import itertools, random, math
from fractions import Fraction as Fr
from math import comb
random.seed(5)
def gauss(rows,u):  # columns=vectors; solve sum x_j v_j=u ; exact fraction-free; returns det,xs*det
    n=len(u); a=[[rows[j][i] for j in range(n)]+[u[i]] for i in range(n)]; prev=1; s=1
    for k in range(n):
        p=next((i for i in range(k,n) if a[i][k]!=0),None)
        if p is None: return 0,None
        if p!=k: a[p],a[k]=a[k],a[p]; s=-s
        pk=a[k][k]
        for i in range(n):
            if i!=k:
                f=a[i][k]
                a[i]=[(x*pk-f*y)//prev for x,y in zip(a[i],a[k])]
        prev=pk
    return s*prev,[s*a[i][n] for i in range(n)]
def coherent(facets):  # facets ordered tuples; every ridge twice with opposite sign -> True
    r={}
    for t in facets:
        for i in range(len(t)):
            x=t[:i]+t[i+1:]; o=sorted(range(len(x)),key=lambda k:x[k]); inv=sum(1 for a in range(len(o)) for b in range(a) if o[b]>o[a])
            r.setdefault(tuple(sorted(x)),[]).append((-1)**(i+inv))
    return all(sorted(v)==[-1,1] for v in r.values())
def fvec(facets):
    n=len(facets[0]); return [len({s for t in facets for s in itertools.combinations(sorted(t),k)}) for k in range(1,n+1)]
def euler(facets): return sum((-1)**i*f for i,f in enumerate(fvec(facets)))
def deg(facets,C,u):
    d=p=0
    for t in facets:
        D,x=gauss([C[v] for v in t],u); assert D!=0 and all(x)
        s=1 if D>0 else -1; p+=s>0
        if all((y>0)==(D>0) for y in x): d+=s
    return d,p
def swap(t): return (t[1],t[0])+t[2:]
SC=10**24
from mpmath import mp,mpf,cos,sin,pi
mp.dps=60
def gam(y): return [int(mp.nint(SC*f)) for f in (cos(y),sin(y),cos(3*y),sin(3*y))]
def build(m,n,S=None,eps=mpf(10)**-5):
    if S is None: S=set(random.sample(range(m),n))
    cyc=[];C={};dbl=[]
    for i in range(m):
        y=pi*i+pi*i/m
        v=len(cyc);cyc.append(v);C[v]=gam(y)+[0]
        if i in S: v=len(cyc);cyc.append(v);C[v]=gam(y+eps)+[0];dbl.append((v-1,v))
    M=len(cyc);E=[(j,(j+1)%M) for j in range(M)]
    K1=[a+b for a,b in itertools.combinations(E,2) if not set(a)&set(b)]
    a,b=M,M+1;C[a]=[0,0,0,0,SC];C[b]=[0,0,0,0,-SC]
    K=[t+(a,) for t in K1]+[swap(t)+(b,) for t in K1]
    hist=[];nx=M+2;taus=[]
    for h in(a,b):
        for (i1,i2) in dbl:
            tau=(i1,i2,h);w=nx;nx+=1;C[w]=[-(x+y+z) for x,y,z in zip(C[i1],C[i2],C[h])]
            nk=[]
            for t in K:
                if set(tau)<=set(t):
                    for z in tau: nk.append(tuple(w if q==z else q for q in t))
                else: nk.append(t)
            assert len(nk)>len(K);K=nk;taus.append(tau+(w,));hist.append(list(K))
    return K,C,hist,taus,M
def testC():
    for m,n in [(5,0),(5,1),(5,2),(5,5),(7,1),(7,3),(7,7),(9,2),(9,4),(11,5),(13,3),(15,2)]:
        K,C,hist,taus,M=build(m,n);V=len(C);want=(m-1)*(m-3)//8+n*(m-3)+n*(n-1)
        assert V==m+3*n+2 and coherent(K) and euler(K)==2
        ds={deg(K,C,[random.randint(-SC,SC) for _ in range(5)])[0] for _ in range(4 if V<30 else 2)}
        inc=[]
        if V<26:
            u=[random.randint(-SC,SC) for _ in range(5)];inc=[deg(k,C,u)[0] for k in hist];inc=[abs(b-a) for a,b in zip(inc,inc[1:])]
        f=fvec(K);print('C',m,n,'V',V,'F',len(K),'deg',ds,'want',want,'E',f[1],'missing',comb(V,2)-f[1],'steps',inc)
        assert {abs(x) for x in ds}=={want}
def side(P,t,x):
    A=[[p[i]-P[t[0]][i] for i in range(len(x))] for p in [P[v] for v in t[1:]]+[x]]
    D,_=gauss(A,[1]*len(x)) ;return (D>0)-(D<0)
def hullcheck(K,P):
    L=math.lcm(*[Fr(x).denominator for p in P.values() for x in p]);P={v:[int(x*L) for x in p] for v,p in P.items()}
    for t in K:
        s={side(P,t,P[v]) for v in P if v not in t}
        if s not in({1},{-1}): return False
    return True
def convexC(m,n):
    K,C,hist,taus,M=build(m,n)
    P={j:[Fr((2*j-M+1)**e) for e in range(1,5)]+[Fr(0)] for j in range(M)}
    ctr=[sum(P[j][i] for j in range(M))/M for i in range(5)]
    P[M]=ctr[:4]+[Fr(1)];P[M+1]=ctr[:4]+[Fr(-1)]
    allv=list(P);cen=[sum(P[v][i] for v in allv)/len(allv) for i in range(5)]
    for (x1,x2,h,w),k in zip(taus,hist):
        mid=[(P[x1][i]+P[x2][i]+P[h][i])/3 for i in range(5)];d=Fr(1,16)
        while True:
            P[w]=[mm+d*(mm-c) for mm,c in zip(mid,cen)]
            if hullcheck(k,P): break
            d/=4
            assert d>Fr(1,10**40)
    # integer scaling
    print('convex',m,n,'V',len(P),'all facets supporting',hullcheck(K,P),'last push',d); return hullcheck(K,P)
def gale(V,n):
    out=[]
    for t in itertools.combinations(range(1,V+1),n):
        s=set(t);o=[x for x in range(1,V+1) if x not in s]
        if all(sum(1 for x in t if a<x<b)%2==0 for a,b in zip(o,o[1:])): out.append(t)
    return out
def testD():
    for n in range(2,9):
        r=n//2
        for V in range(n+1,n+7 if n<7 else n+6):
            if (V%2==1)!=(n%2==0): continue
            fs=gale(V,n);typ=[]
            for t in fs:
                run=0
                while run+1 in t: run+=1
                typ.append((run%2==0)==(n%2==0))  # type I
                # explicit description
                L=set(t)
                if n%2==0: rest=L if typ[-1] else L-{1,V}
                else: rest=L-{1} if typ[-1] else L-{V}
                rs=sorted(rest); assert all(rs[2*i]+1==rs[2*i+1] for i in range(len(rs)//2)) and len(rs)==(n if n%2==0 and typ[-1] else n-2 if n%2==0 else n-1)
            ts=sorted(random.sample(range(-15,16),V));C={i+1:[(-1)**(i+1)*x**e for e in range(n)] for i,x in enumerate(ts)}
            K=[t if ty else swap(t) for t,ty in zip(fs,typ)];assert coherent(K)
            # facets support
            for t in fs:
                assert len({(D>0) for x in range(1,V+1) if x not in t for D in [gauss([[ts[j-1]**e for e in range(n+1)] for j in t+(x,)],[1]*(n+1))[0]]})==1
            tau=ts[-1]+1;us=[[tau**e for e in range(n)]]+[[random.randint(-10**6,10**6) for _ in range(n)] for _ in range(2)]
            R=[deg(K,C,u) for u in us];want=comb((V-1)//2 if n%2==0 else (V-2)//2,r)
            assert all(abs(d)==want and p in(0,len(K)) for d,p in R),(n,V,R,want)
            f=fvec(K);B={2:0,3:1,4:2}.get(n,(n-1)*(n-2)/4)
            print('D n',n,'V',V,'F',len(K),'d',want,('A1 bound %.3f slack %.3f'%(len(K)/2-f[n-3]/(4*B),len(K)/2-f[n-3]/(4*B)-want)) if n>2 else '')
def altK(V,n):
    if n==2: k=(V-1)//2; return [(i,(i+1)%V) for i in range(V)],{i:[int(1e6*math.cos(2*math.pi*k*i/V)),int(1e6*math.sin(2*math.pi*k*i/V))] for i in range(V)}
    if V==n+1: return [t if i%2==0 else swap(t) if n>1 else t for i in range(n+1) for t in [tuple(x for x in range(n+1) if x!=i)]],{i:([int(i==j) for j in range(n)] if i<n else [-1]*n) for i in range(n+1)}
    fs=gale(V,n);K=[]
    for t in fs:
        run=0
        while run+1 in t: run+=1
        K.append(t if (run%2==0)==(n%2==0) else swap(t))
    return K,{i+1:[(-1)**(i+1)*(2*i-V+1)**e for e in range(n)] for i in range(V)}
def join(X,Y):
    K,C=X;L,D=Y;a=len(next(iter(C.values())));b=len(next(iter(D.values())))
    return [tuple(('l',v) for v in s)+tuple(('r',v) for v in t) for s in K for t in L],{**{('l',v):c+[0]*b for v,c in C.items()},**{('r',v):[0]*a+c for v,c in D.items()}}
def rel(K,C):
    nm={v:i for i,v in enumerate(C)};return [tuple(nm[v] for v in t) for t in K],{nm[v]:c for v,c in C.items()}
S0=([(0,),(1,)],{0:[1],1:[-1]})
def slackA(name,K,C):
    K,C=rel(K,C);n=len(K[0]);u=[random.randint(-10**8,10**8)for _ in range(n)];d=abs(deg(K,C,u)[0]);f=fvec(K);B={3:1,4:2}.get(n,Fr((n-1)*(n-2),4));sl=Fr(len(K),2)-Fr(f[n-3])/(4*B)-d
    print('join',name,'n',n,'V',len(C),'F',len(K),'d',d,'slack',sl,'=%.3f'%sl);assert sl>=0
    return n,sl
def testJ():
    pcs={(2,3):altK(3,2),(2,5):altK(5,2),(2,7):altK(7,2),(3,4):altK(4,3),(3,6):altK(6,3),(3,8):altK(8,3),(4,5):altK(5,4),(4,7):altK(7,4),(4,9):altK(9,4),(5,6):altK(6,5),(5,8):altK(8,5),(1,2):S0,(6,9):altK(9,6)}
    for (a,x),(b,y) in itertools.combinations_with_replacement(pcs,2):
        if 3<=a+b<=8 and len(pcs[a,x][0])*len(pcs[b,y][0])<700: slackA(((a,x),(b,y)),*join(pcs[a,x],pcs[b,y]))
    p=altK(5,2);slackA('5gon^3',*join(p,join(p,p)));p=altK(3,2);slackA('3gon^3',*join(p,join(p,p)))
if __name__=='__main__':
    import sys
    if 'D' in sys.argv: testD()
    if 'C' in sys.argv: testC()
    if 'H' in sys.argv: convexC(5,1);convexC(5,2);convexC(7,1)
    if 'J' in sys.argv: testJ()
