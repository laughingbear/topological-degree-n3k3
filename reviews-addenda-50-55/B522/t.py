from fractions import Fraction as F
import random,bisect,sys
from itertools import product
def hull(lines): # upper envelope of (s,t)
    d={}
    for s,t in lines:
        if s not in d or d[s]<t: d[s]=t
    L=sorted(d.items()); H=[];B=[]
    for s,t in L:
        while H:
            z=(H[-1][1]-t)/(s-H[-1][0])
            if B and z<=B[-1]: H.pop();B.pop()
            else: break
        if H:B.append(z)
        H.append((s,t))
    return H,B
def ev(c,y):
    H,B=c; s,t=H[bisect.bisect_left(B,y)]; return s*y+t
def N(p,q,x): t,w=x; return tuple(p[i]+t*q[i]-w[i] for i in range(3))
def curve(P,Q,x):
    L=[]
    for p in P:
        for q in Q:
            n=N(p,q,x); assert n[0]>0
            L.append((F(-n[1])/n[0],F(-n[2])/n[0]))
    return hull(L)
def meets(c,d):
    """list of meeting points of two convex PL graphs; returns (pts, coincide)"""
    pts=sorted(set(c[1]+d[1])); 
    if not pts: pts=[F(0)]
    pts=[pts[0]-1]+pts+[pts[-1]+1]; h=lambda y:ev(c,y)-ev(d,y)
    v=[h(y) for y in pts]; res=set(); co=False
    for i in range(len(pts)-1):
        a,b=v[i],v[i+1]
        if a==0 and b==0: co=True
        if a==0: res.add(pts[i])
        if b==0: res.add(pts[i+1])
        if a*b<0: res.add(pts[i]+(pts[i+1]-pts[i])*a/(a-b))
    sl=c[0][0][0]-d[0][0][0]           # left ray
    if v[0]*sl>0: res.add(pts[0]-v[0]/sl)
    sr=c[0][-1][0]-d[0][-1][0]
    if v[-1]*sr<0: res.add(pts[-1]-v[-1]/sr)
    return sorted(res),co
def arcs(C):
    n=len(C); S=set()
    for i in range(n):
        S|=set(C[i][1])
        for j in range(i): S|=set(meets(C[i],C[j])[0])
    S=sorted(S)
    if not S: return 1
    mid=[S[0]-1]+[(a+b)/2 for a,b in zip(S,S[1:])]+[S[-1]+1]
    prev=None;k=0
    for y in mid:
        v=[ev(c,y) for c in C]; m=v.index(min(v))
        if m!=prev:k+=1;prev=m
    return k
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def DET(P,Q,X):
    for i in range(len(X)):
        for j in range(i):
            s={ (lambda d:(d>0)-(d<0))(det(N(p,q,X[i]),N(p,q,X[j]))) for p in P for q in Q}
            if len(s)>1: return False
            if 0 in s: return False
    return True
if __name__=="__main__":
    for k,m in [(4,4),(8,8),(12,12),(4,2),(6,9),(5,3)]:
        P=[(1,-2*j,j*j) for j in range(-k,k+1) if j%2==0]; Q=[(1,-2*j,j*j) for j in range(-k,k+1) if j%2]
        X=[]
        for i in range(m):
            s=F(2*i-m+1,2*m); X.append(((1-s/2)/(1+s/2),(0,0,(s*s/4)/(1+s/2))))
        C=[curve(P,Q,x) for x in X]
        print("example k,m",k,m,"sizes",len(P),len(Q),m,"arcs",arcs(C),"formula",2*k*(m-1)+1,"DET",DET(P,Q,X))
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    import time;T=time.time()
    st=dict(ok=0,pairs=0,met=0,bad=0,arcbad=0,deg=0,degmet=0,ctrl=0,ctrlbad=0,ctrlmax=0,wall=0)
    R=random.randint
    while time.time()-T<80:
        deg=random.random()<.5; near=random.random()<.5
        sz=[R(2,4),R(2,4),R(2,4)]; r=R(2,9)
        z=lambda:0 if deg and random.random()<.7 else R(0,12)
        if near:
            P=[(R(1,9),R(1,9),z()) for _ in range(sz[0])];Q=[(R(1,9),-R(1,9),z()) for _ in range(sz[1])]
            X=[(F(R(1,12),R(1,6)),(0 if random.random()<.5 else F(R(-3,3),4),0 if random.random()<.5 else F(R(-3,3),4),z())) for _ in range(sz[2])]
        else:
            P=[(R(1,9),R(-r,r),z()) for _ in range(sz[0])];Q=[(R(1,9),R(-r,r),z()) for _ in range(sz[1])]
            X=[(F(R(1,12),R(1,6)),(F(R(-6,1),2),R(-r,r),z())) for _ in range(sz[2])]
        if any(N(p,q,x)[0]<=0 for p in P for q in Q for x in X): continue
        d=DET(P,Q,X); C=[curve(P,Q,x) for x in X]
        mx=0
        for i in range(len(X)):
            for j in range(i):
                ms,co=meets(C[i],C[j]); n=len(ms)+(5 if co else 0)
                if d:
                    st['pairs']+=1; st['met']+=n==1; st['bad']+=n>1
                    for y in ms:
                        if y in C[i][1] or y in C[j][1]: st['wall']+=1
                elif not co: mx=max(mx,n)
        if d:
            st['ok']+=1; st['arcbad']+=arcs(C)>len(X)
        else: st['ctrl']+=1; st['ctrlbad']+=mx>1; st['ctrlmax']=max(mx,st['ctrlmax'])
    print(st)
