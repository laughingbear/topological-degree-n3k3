import random
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
random.seed(11)
def rref(M):
    M=[[F(x) for x in r] for r in M]; piv=[]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[x/q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    return M,piv
def meets_badly(s,t):
    """cones over triangles s,t in R^4 (3 independent vectors each): do they meet outside 0 / one common corner ray?
    solve sum x_i s_i = sum y_j t_j, x,y>=0 : extreme rays of the 6-variable cone by supports"""
    com=[p for p in s if p in t]
    if len(com)>=2: return True
    rows=[[s[i][k] for i in range(3)]+[-t[j][k] for j in range(3)] for k in range(4)]
    for r in range(1,7):
        for I in combinations(range(6),r):
            M=[[row[i] for i in I] for row in rows]; R,p=rref(M)
            if len(p)!=r-1: continue
            free=[c for c in range(r) if c not in p][0]; v=[0]*r; v[free]=F(1)
            for q,c in enumerate(p): v[c]=-R[q][free]
            if not all(x>0 for x in v): continue
            x=[0]*6
            for i,z in zip(I,v): x[i]=z
            pt=[sum(x[i]*s[i][k] for i in range(3)) for k in range(4)]
            if com and sum(1 for i in range(3) if x[i])==1 and s[[i for i in range(3) if x[i]][0]]==com[0]: continue
            return True
    return False
cr=lambda p,q:p[0]*q[1]-p[1]*q[0]
def inside(a1,u,a):  # a1 strictly inside cone(u,a) in the plane
    d=cr(u,a)
    if d==0: return False
    s=1 if d>0 else -1
    return cr(u,a1)*s>0 and cr(a1,a)*s>0
# D1: implication (rule fires => members conflict); and iff for same c
def rv(k): 
    while True:
        p=(random.randint(-k,k),random.randint(-k,k))
        if p!=(0,0): return p
def par(p,q): return cr(p,q)==0 and p[0]*q[0]+p[1]*q[1]>0
fired=same=samec=0
for _ in range(12000):
    a,a1,b,b1,u,v=(rv(6) for _ in range(6)); u1,v1=(u,v) if random.random()<.5 else (rv(6),rv(6))
    if par(a,a1) or par(b,b1): continue
    s=((*a,0,0),(0,0,*b),(*u,*v)); t=((*a1,0,0),(0,0,*b1),(*u1,*v1))
    rule=inside(a1,u,a) and inside(b1,v,b); 
    if (u,v)==(u1,v1):
        if 0 in(cr(u,a),cr(u,a1),cr(v,b),cr(v,b1)): continue   # non-degenerate
        r2=rule or (inside(a,u,a1) and inside(b,v,b1)); samec+=1; same+=r2
        assert meets_badly(s,t)==r2
    elif rule: fired+=1; assert meets_badly(s,t)
print('D1: same c, iff ok in',samec,'(crossing',same,'); different c, rule fired and crosses',fired)
# formula check
def bound(A,B,C):
    ce=lambda x,y:-(-x//y)
    return min((2*r+2*q+4)*C+4*ce(A,r)*ce(B,q)*(r+q-1)+A+B+C for r in range(1,A+1) for q in range(1,B+1))
for n in (100,400,900): print('n',n,'best bound/n^1.5',bound(n,n,n)/n**1.5,'(8sqrt2=11.31)')
# best r=q
for n in (10**4,10**6,10**8):
    r=isqrt(2*n); ce=-(-n//r); print(n,((4*r+4)*n+4*ce*ce*(2*r-1)+3*n-8*2**.5*n**1.5)/n)
# always-form: ratio of min(trivial, bound) to sqrt(ABC)+A+B+C
mx=0
for A in (1,2,3,5,9,17,40,90):
    for B in (1,2,3,5,9,17,40,90):
        for C in (1,2,3,5,9,17,40,90,300,2000,9000):
            mx=max(mx,min(bound(A,B,C),A*B,A*C,B*C)/((A*B*C)**.5+A+B+C))
print('largest constant needed in the general form (tested sizes)',mx)
# own sharp example: s^2=n, cells s x s; c at corner of cell; antidiagonal
def fam(s,cells):
    n=s*cells; T=[]
    for x in range(cells):
        for y in range(cells):
            c=(F(x*s)+F(1,2),F(y*s)+F(1,2)) ; h=F(random.randint(1,9),10)
            # point on segment between (c0,0,0) and (0,c1,1) : in cone form u=(1-h)(c0,1), v=h(c1,1)
            cc=((1-h)*c[0],1-h,h*c[1],h)
            for i in range(1,s+1):
                T.append(((F(x*s+i),F(1),F(0),F(0)),(F(0),F(0),F(y*s+s+1-i),F(1)),cc))
    return n,cells*cells,T
for s,k in ((2,2),(3,2),(2,3),(3,3)):
    n,nc,T=fam(s,k); bad=sum(meets_badly(x,y) for x,y in combinations(T,2))
    print('sharp family |A|=|B|=',n,'|C|=',nc,'triangles',len(T),'= sqrt(ABC) =',(n*n*nc)**.5,'conflicts',bad)
# greedy families under the necessary D1 rule + edge-disjointness only, A,B all round the origin; compare with every (r,q)
import math
def greedy(nA,nB,nC,tries,flat):
    def pts(n):
        if flat: return [(i,1) for i in range(n)]
        s=set()
        while len(s)<n:
            p=(random.randint(-10**6,10**6),random.randint(-10**6,10**6)); s.add(p)
        return sorted(s,key=lambda p:math.atan2(p[1],p[0]))
    A,B=pts(nA),pts(nB); G=[]
    if flat: Cc=[((F(random.randint(1,4*nA),4)+F(1,9),1),(F(random.randint(1,4*nB),4)+F(1,9),1)) for _ in range(nC)]
    else: Cc=[(rv(10**6),rv(10**6)) for _ in range(nC)]
    AB=set();AC=set();BC=set()
    # local proposals: small rectangles first
    prop=[]
    for ci,(u,v) in enumerate(Cc):
        IA={}
        for i,a in enumerate(A):
            if cr(u,a): IA[i]=sum(inside(x,u,a) for x in A)
        IB={}
        for i,b in enumerate(B):
            if cr(v,b): IB[i]=sum(inside(x,v,b) for x in B)
        for i in IA:
            for j in IB: prop.append(((IA[i]+1)*(IB[j]+1)+random.random(),i,j,ci))
    prop.sort()
    for _,i,j,ci in prop:
        if (i,j) in AB or (i,ci) in AC or (j,ci) in BC: continue
        u,v=Cc[ci]; ok=True
        for (i1,j1,c1) in G:
            u1,v1=Cc[c1]
            if (inside(A[i1],u,A[i]) and inside(B[j1],v,B[j])) or (inside(A[i],u1,A[i1]) and inside(B[j],v1,B[j1])): ok=False;break
        if ok: G.append((i,j,ci)); AB.add((i,j)); AC.add((i,ci)); BC.add((j,ci))
    return len(G)
for n in (8,16,28,40):
    for flat in (0,1):
        g=greedy(n,n,n,1,flat); assert g<=bound(n,n,n); print('greedy (D1 rule only) n',n,'flat',flat,'size',g,g/n**1.5,'bound',bound(n,n,n))
