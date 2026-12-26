# reader's own program for Theorem D; exact integers
import random
from itertools import product
from collections import Counter,defaultdict
random.seed(342)
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
def cross(e,f,t):  # is a ray strictly inside cone(e,f) also strictly inside cone(t)? None if degenerate
    v=[e,f,*[[-x for x in p] for p in t]]
    k=[(-1)**i*det([list(v[j]) for j in range(5) if j!=i]) for i in range(5)]
    if 0 in k: return None
    return all(x>0 for x in k) or all(x<0 for x in k)
d2=lambda p,q:p[0]*q[1]-p[1]*q[0]
def between(x,u,a): # x strictly inside cone(u,a) in the plane
    D=d2(u,a); return D!=0 and d2(u,x)*D>0 and d2(x,a)*D>0
R=lambda s:random.choice([z for z in range(-s,s+1) if z])
n=yes=0
for _ in range(150000):
    s=random.choice([3,6,30,1000])
    a,a2,b,b2=[(R(s),R(s)) for _ in range(4)]; c=[R(s) for _ in range(4)]
    r=cross([*a2,0,0],[0,0,*b2],([*a,0,0],[0,0,*b],c))
    if r is None: continue
    n+=1; yes+=r
    assert r==(between(a2,c[:2],a) and between(b2,c[2:],b))
print('D1 crossing rule: cases',n,'crossing',yes,'all agree')
def fam(A,B,C,pref,tries):
    """greedy free family; corners as (kind,index); freedom tested with the generic cross()"""
    P={}
    for i,x in enumerate(A): P['a',i]=[*x,0,0]
    for i,x in enumerate(B): P['b',i]=[0,0,*x]
    for i,x in enumerate(C): P['c',i]=list(x)
    F=[];used=set()
    for (i,j,k) in pref:
        t=(('a',i),('b',j),('c',k)); E=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]
        if any(e in used for e in E): continue
        ok=det([P[t[0]][:],P[t[1]][:],P[t[2]][:],[1,3,7,11]])!=0
        for s in F:
            if not ok: break
            for x,y in ((t,s),(s,t)):
                for e in ((x[0],x[1]),(x[0],x[2]),(x[1],x[2])):
                    if e[0] in y or e[1] in y: continue
                    if cross(P[e[0]],P[e[1]],[P[z] for z in y]) is not False: ok=False;break
                if not ok: break
        if ok: F.append(t); used|=set(E)
    return F
import math
def cyc(A): return sorted(range(len(A)),key=lambda i:math.atan2(A[i][1],A[i][0]))
def check(A,B,C,F):
    ia={x:n for n,x in enumerate(cyc(A))}; ib={x:n for n,x in enumerate(cyc(B))}
    info=[]; z=0
    for t in F:
        a,b,c=A[t[0][1]],B[t[1][1]],C[t[2][1]]; u,v=c[:2],c[2:]
        if tuple(u)==(0,0) or tuple(v)==(0,0): z+=1; continue
        I=sum(between(x,u,a) for x in A) if d2(a,u) else -1; J=sum(between(x,v,b) for x in B) if d2(b,v) else -1
        info.append((ia[t[0][1]],ib[t[1][1]],t[2][1],I,J,d2(a,u)>0,d2(b,v)>0))
    assert z<=len(A)+len(B)+len(C)
    tight=0
    for r in range(1,len(A)+1):
        for q in range(1,len(B)+1):
            assert sum(x[3]<r for x in info)<=(2*r+2)*len(C) and sum(x[4]<q for x in info)<=(2*q+2)*len(C)
            g=defaultdict(set); m=0
            for x in info:
                if x[3]>=r and x[4]>=q: g[x[0]//r,x[1]//q,x[5],x[6]].add(x[:2]);m+=1
            for G in g.values():
                assert len(G)<=r+q-1; tight=max(tight,len(G)/(r+q-1))
            for key,G in g.items():
                sx=1 if key[2] else -1; sy=1 if key[3] else -1
                for p in G:
                    for w in G: assert not((w[0]-p[0])*sx>0 and (w[1]-p[1])*sy>0)
            b=(2*r+2*q+4)*len(C)+4*(-(-len(A)//r))*(-(-len(B)//q))*(r+q-1)+len(A)+len(B)+len(C)
            assert len(F)<=b
    return tight
def dist(L):
    s={}
    for x in L: g=math.gcd(*x); s[tuple(y//g for y in x)]=x
    return list(s.values())
tot=Counter();big=0;T=0
for rep in range(150):
    kind=rep%5; n=random.choice([5,8,11])
    if kind==0:  # surround 0
        A=dist([(R(50),R(50)) for _ in range(n)]);B=dist([(R(50),R(50)) for _ in range(n)]);C=[[R(50) for _ in range(4)] for _ in range(n)]
    elif kind==1: # points on two skew lines, generic C in R^3: coordinates (x,s | y,t), height split
        A=[(i*101+R(9),100) for i in range(n)];B=[(i*101+R(9),100) for i in range(n)]
        C=[[random.randint(-300,n*130),R(200),random.randint(-300,n*130),R(200)] for _ in range(n)]
    elif kind==2: # C between (u,v both positive heights): midpoints of random a b, pushed a little
        A=[(i*101+R(9),100) for i in range(n)];B=[(i*101+R(9),100) for i in range(n)]
        C=[[random.randint(0,n*101),99+R(3),random.randint(0,n*101),97+R(3)] for _ in range(n)]
    elif kind==3: # members with u=0 or v=0 too
        A=dist([(R(50),R(50)) for _ in range(n)]);B=dist([(R(50),R(50)) for _ in range(n)])
        C=[[0,0,R(50),R(50)] for _ in range(n//2)]+[[R(50),R(50),0,0] for _ in range(n//2)]+[[R(50) for _ in range(4)] for _ in range(3)]
    else: # sum rule: c high with negative part (o-side)
        A=[(i*101+R(9),100) for i in range(n)];B=[(i*101+R(9),100) for i in range(n)]
        C=[[-(k*203)+R(9)-0,-100+R(5),-(k*203)*(rep%2)-R(9),-100+R(5)] for k in range(n)]
    al=list(product(range(len(A)),range(len(B)),range(len(C))))
    if kind in(0,1,3) and rep%2: random.shuffle(al)
    else:
        def cost(t): a,b,c=A[t[0]],B[t[1]],C[t[2]]; return sum(between(x,c[:2],a) for x in A)*sum(between(x,c[2:],b) for x in B)+random.random()
        al.sort(key=cost)
    F=fam(A,B,C,al,0) if kind!=3 else [t for t in fam(A,B,C,al,0)]
    T=max(T,check(A,B,C,F)); tot[kind]+=1; big=max(big,len(F)/n)
print('free families tested',dict(tot),'largest members/n',big,'largest filling of r+q-1',T)
