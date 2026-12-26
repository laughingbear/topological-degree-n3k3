# chain lemma + P4 counting facts, exact, own program
import random, sys, time
from fractions import Fraction as F
from itertools import combinations
random.seed(3); t0=time.time()
from math import gcd
def solve(M,b):
    n=len(M);A=[[F(x) for x in r]+[F(y)] for r,y in zip(M,b)]
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]!=0),None)
        if p is None: return None
        A[i],A[p]=A[p],A[i]; q=A[i][i]; A[i]=[x/q for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0:
                m=A[r][i]; A[r]=[x-m*y for x,y in zip(A[r],A[i])]
    return [r[-1] for r in A]
ev=lambda f,p: f[0]*p[0]+f[1]*p[1]+f[2]*p[2]+f[3]
def pieces(P,Y,H):
    out={}
    for q in combinations(Y,4):
        if any(set(q)<=set(o) for o in out): continue
        f=solve([list(P[i])+[1] for i in q],[H[i] for i in q])
        if f is None: return None
        d=[H[i]-ev(f,P[i]) for i in Y]
        if min(d)>=0: out[tuple(i for i,x in zip(Y,d) if x==0)]=f
    return out
tests=mem=bad=0; dep={}; pairbad=big=0
while time.time()-t0<100:
    n=13; P=[tuple(random.randint(-60,60) for _ in range(3)) for _ in range(n)]
    X=[list(range(n))]; Hs=[];A=[];side=[]
    ok=True
    while len(X[-1])>=5 and len(X)<5:
        Y=X[-1]; k=random.randint(2,3)
        fs=[[random.randint(-3,3) for _ in range(3)]+[random.randint(-40,40)] for _ in range(k)]
        H={i:F(max(ev(f,P[i]) for f in fs)) for i in Y}
        for i in Y:
            if random.random()<.1: H[i]+=random.randint(1,30)
        pc=pieces(P,Y,H)
        if pc is None: ok=False;break
        ch=sorted(pc,key=len); L=ch[-1]
        if len(L)==len(Y): break
        for o in ch[:-1]: side.append((len(Hs),o,pc[o]))
        Hs.append(H);A.append(pc[L]);X.append(list(L))
    if not ok or not Hs: continue
    K=len(Hs); side.append((K-1,tuple(X[-1]),A[-1]))
    # facts: size <= (n+3)/2 off the chain, <=3 common points, non-hull pairs once
    for lv,o,f in side[:-1]:
        if 2*len(o)-3>n: big+=1
    for (_,o,_),(_,u,_) in combinations(side,2):
        if len(set(o)&set(u))>3: pairbad+=1
    for _ in range(12):
        Xp=[i for i in range(n) if random.random()<random.choice([.4,.6])]
        tr={tuple(sorted(set(o)&set(Xp))) for _,o,_ in side}; tr=[t for t in tr if len(t)==3]
        if not tr: continue
        # vector heights (lexicographic = eps_0>>eps_1>>...): one H for all triangles
        tests+=1
        for lv,o,f in side:
            t=tuple(sorted(set(o)&set(Xp)))
            if len(t)!=3: continue
            mem+=1; dep[lv]=dep.get(lv,0)+1
            G=[]
            for l in range(K):
                if l<lv: G.append(A[l])
                elif l==lv: G.append(f)
                else:
                    # any affine function equal to H^l (0 off X^l) on t
                    r=None
                    while r is None:
                        aux=[random.randint(-50,50) for _ in range(3)]+[1]
                        r=solve([list(P[i])+[1] for i in t]+[aux],[Hs[l].get(i,F(0)) for i in t]+[random.randint(-9,9)])
                    G.append(r)
            for q in Xp:
                dv=[Hs[l].get(q,F(0))-ev(G[l],P[q]) for l in range(K)]
                first=next((x for x in dv if x!=0),F(0))
                if (q in t and any(dv)) or (q not in t and first<=0): bad+=1
print("chains thinned",tests,"triangles",mem,"by level",dep,"violations",bad,"| pieces sharing >3:",pairbad,"side pieces above (n+3)/2:",big)
