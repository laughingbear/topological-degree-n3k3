from fractions import Fraction as F
import random, itertools, sys
# exact. vectors a=(1,a2,p), b=(0,1,q), x=(1,t,w); e=(1,0,0) after choice of coordinates
def gen(rng,n,D=6):
    r=lambda lo,hi:F(rng.randint(lo,hi))
    a2=[r(-2,2) for _ in range(n)]; t=[r(3,8) for _ in range(n)]
    p=[(r(0,D),r(-D,D),r(-D,D)) for _ in range(n)]
    q=[(r(0,D),r(-D,D),r(-D,D)) for _ in range(n)]
    w=[(r(-D,-1),r(-D,D),r(-D,D)) for _ in range(n)]
    return a2,p,q,t,w
dot=lambda u,v:sum(a*b for a,b in zip(u,v))
def faces(K,heights):
    a2,p,q,t,w=K;n=len(p);out={}
    for sg in (1,-1):
      for s in heights:
        # eta=(X,s,sg)
        def root(i,j,x):
            c=[p[i][k]+(t[x]-a2[i])*q[j][k]-w[x][k] for k in range(3)]
            return -(c[1]*s+c[2]*sg)/c[0]
        X=min(max(root(i,j,x) for i in range(n) for j in range(n)) for x in range(n))
        eta=(X,s,F(sg))
        for m in itertools.product(range(n),repeat=3):
            y=full(K,m,eta)
            if check(K,m,y): out.setdefault(m,(y,sg,s))
    return out
def full(K,m,eta):
    a2,p,q,t,w=K
    y2=-dot(eta,q[m[1]]); y1=-a2[m[0]]*y2-dot(eta,p[m[0]])
    return (y1,y2)+tuple(eta)
def check(K,m,y):  # the definition of Member, in R^5
    a2,p,q,t,w=K;n=len(p)
    for i in range(n):
        A=dot(y,(1,a2[i])+p[i]); B=dot(y,(0,1)+q[i]); C=dot(y,(1,t[i])+w[i])
        for v,z in ((A,i==m[0]),(B,i==m[1]),(C,i==m[2])):
            if (v!=0) if z else (v<=0): return False
    return True
def uphill(K,e):
    a2,p,q,t,w=K;R=range(len(p))
    return all(t[x]-a2[i]>0 for i in R for x in R) and all(dot(e,[p[i][k]+(t[x]-a2[i])*q[j][k]-w[x][k] for k in range(3)])>0 for i in R for j in R for x in R)
def maxfam(ms):
    best=[]
    ok=lambda a,b:sum(x==y for x,y in zip(a,b))<2
    def rec(cur,rest):
        nonlocal best
        if len(cur)>len(best):best=cur
        if len(cur)+len(rest)<=len(best):return
        for k,m in enumerate(rest): rec(cur+[m],[z for z in rest[k+1:] if ok(m,z)])
    rec([],ms);return best
if __name__=="__main__":
    rng=random.Random(368);H=[F(k,3) for k in range(-24,25)];best=0
    from collections import Counter
    cnt=Counter()
    for n in (2,3):
      for _ in range(400):
        K=gen(rng,n); assert uphill(K,(1,0,0))
        fc=faces(K,H); f=maxfam(sorted(fc)); cnt[n,len(f)]+=1
        if len(f)>best and len(set(K[0]))==n==len(set(K[3])):
            best=len(f);keep=(K,f,fc)
    print(cnt); K,f,fc=keep
    for nm,v in zip(("a2","p","q","t","w"),K): print(nm,[tuple(map(str,z)) if isinstance(z,tuple) else str(z) for z in v])
    for m in f: print(m,"y=",[str(z) for z in fc[m][0]],check(K,m,fc[m][0]))
