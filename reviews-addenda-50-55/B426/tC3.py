from base import *
import random, sys
from itertools import product
random.seed(5)
def det(M):
    M=[list(r) for r in M]; n=len(M); s=1; p=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def normal(vs):
    r=len(vs)+1; return [(-1)**i*det([[v[j] for j in range(r) if j!=i] for v in vs]) for i in range(r)]
def general(P,r): return all(det(c) for c in combinations(P,r))
def splits(P,r):
    V=len(P); out=set(); allv=(1<<V)-1; half=False
    for I in combinations(range(V),r-1):
        w=normal([P[i] for i in I]); base=0
        for i in range(V):
            if i not in I and sum(a*b for a,b in zip(w,P[i]))>0: base|=1<<i
        for k in range(1<<(r-1)):
            W=base|sum(1<<I[t] for t in range(r-1) if k>>t&1)
            if W in (0,allv): half=True
            else: out.add(W); out.add(allv^W)
    return out,half
def hull(P4):  # facets of conv of points in R^4 (general position)
    V=len(P4);H=[(1,)+tuple(p) for p in P4];F=[]
    for I in combinations(range(V),4):
        w=normal([H[i] for i in I]); s={sg(sum(a*b for a,b in zip(w,H[i]))) for i in range(V) if i not in I}
        if 0 in s: return None
        if len(s)==1: F.append(I)
    return F
def flips(T,V,k):
    T=set(T)
    for _ in range(k):
        S=faces(T); mv=[]
        for f in S:
            if len(f)==3:
                op=[x for t in T if set(f)<set(t) for x in t if x not in f]
                if tuple(sorted(op)) not in S: mv.append((f,tuple(op)))
            if len(f)==2:
                L=[tuple(x for x in t if x not in f) for t in T if set(f)<set(t)]
                if len(L)==3:
                    c=tuple(sorted({x for l in L for x in l}))
                    if c not in S: mv.append((c,f,1))
        z=random.choice(sorted(mv,key=str))
        if len(z)==2:
            f,op=z
            for x in op: T.remove(tuple(sorted(f+(x,))))
            for e in combinations(f,2): T.add(tuple(sorted(e+op)))
        else:
            c,e,_=z
            for d in combinations(c,2): T.remove(tuple(sorted(d+e)))
            for x in e: T.add(tuple(sorted(c+(x,))))
    return T
def orient(T):
    T=sorted(T); o={T[0]:1}; st=[T[0]]; by={}
    for t in T:
        for i in range(4): by.setdefault(t[:i]+t[i+1:],[]).append((t,i))
    while st:
        t=st.pop()
        for i in range(4):
            (t1,i1),(t2,i2)=by[t[:i]+t[i+1:]]
            u,j=(t2,i2) if t1==t else (t1,i1)
            v=-o[t]*(-1)**(i+j)
            if u in o: assert o[u]==v
            else: o[u]=v; st.append(u)
    return o
def cover(T,P,o,tries=6):
    """set of (number +, number -) of tetra cones over random generic points"""
    out=set()
    for _ in range(tries*4):
        co=[random.randint(1,50) for _ in range(4)] 
        t=random.choice(sorted(T)); z=[sum(co[i]*P[t[i]][k] for i in range(4)) for k in range(4)]
        if random.random()<.4: z=[random.randint(-99,99) for _ in range(4)]
        pl=mi=0; bad=False
        for t in T:
            M=[P[i] for i in t]; d=sg(det(M)); s=[sg(det(M[:i]+[z]+M[i+1:]))*d for i in range(4)]
            if min(s)>=0 and 0 in s: bad=True;break
            if min(s)>0:
                if d*o[t]>0: pl+=1
                else: mi+=1
        if not bad: out.add((pl,mi))
    return out
def cz(S,P,z):
    """number of relatively open cones (r=4) containing z, z any point"""
    n=0
    for s in S:
        k=len(s); idx=[i for i in range(len(P)) if i not in s][:4-k]
        M=[P[i] for i in s]+[P[i] for i in idx]; d=sg(det(M))
        cf=[sg(det(M[:i]+[z]+M[i+1:]))*d for i in range(4)]
        if all(x>0 for x in cf[:k]) and all(x==0 for x in cf[k:]): n+=1
    return n
from collections import Counter
C=Counter()
NT=int(sys.argv[1])
for it in range(NT):
    V=random.choice([6,7,8]); r=random.choice([4,4,5])
    P=[[random.randint(-60,60) for _ in range(4)] for _ in range(V)]
    if random.random()<.5: P=[[x*40//max(1,int(sum(t*t for t in p)**.5)) for x in p] for p in P]
    F_=hull(P)
    if not F_ or len({i for t in F_ for i in t})<V: continue
    T=set(F_)
    if random.random()<.45: T=flips(T,V,random.randint(1,3))
    if len(faces(T))!=0 and len({i for t in T for i in t})<V: continue
    if r==4:
        rad=random.choice([0,10,60,150])
        z=[random.randint(-rad,rad) for _ in range(4)]; Q=[[x-y for x,y in zip(p,z)] for p in P]
        # free rescaling keeps rays
    else: Q=[[1]+p for p in P]
    noise=random.choice([0,0,3,12,30]); Q=[[x+random.randint(-noise,noise) for x in p] for p in Q]
    if not general(Q,r): continue
    S=faces(T); sp,half=splits(Q,r)
    ch={}
    for s in S:
        k=sum(1<<i for i in s); ch[k]=ch.get(k,0)+(-1)**(len(s)-1)
    good=all(sum(v for k,v in ch.items() if k&W==k)==1 for W in sp)
    if r==5:
        # convex cone border of all: T equals set of facets of cone hull; requires half-space
        fac=set()
        for I in combinations(range(V),4):
            w=normal([Q[i] for i in I]); s={sg(sum(a*b for a,b in zip(w,Q[i]))) for i in range(V) if i not in I}
            if len(s)==1: fac.add(I)
        conv=half and fac==T
        assert good==conv,(Q,T); C['r5',good,'half',half]+=1
    else:
        o=orient(T); cov=cover(T,Q,o)
        same=len({o[t]*sg(det([Q[i] for i in t])) for t in T})==1
        if not half:
            fan=same and cov<= {(1,0),(0,1)}
            assert good==fan,(good,same,cov); C['r4 no half',good]+=1
        else:
            two=cov<={(1,1),(0,0)}
            if good:
                assert two
                # special points: on edges and triangles: c=2 inside, 1 on border
                for s in random.sample(sorted(S),12):
                    z=[sum(Q[i][k]*random.randint(1,9)**0 for i in s) for k in range(4)]
                    n=cz(S,Q,z)
                    # border iff some w>=0 on all Q with w.z=0 : test via facets
                    inb=False
                    for I in combinations(range(V),3):
                        w=normal([Q[i] for i in I]); e=[sg(sum(a*b for a,b in zip(w,q))) for q in Q]
                        if (min(e)>=0 or max(e)<=0) and sum(a*b for a,b in zip(w,z))==0: inb=True
                    assert n==(1 if inb else 2),(n,inb); C['special points']+=1
                # Remark: + part and - part are two triangulations: every simplex inside has one sign
                pos=[t for t in T if o[t]*sg(det([Q[i] for i in t]))>0]; neg=[t for t in T if t not in pos]
                com=faces(pos)&faces(neg)
                for s in com:
                    z=[sum(Q[i][k] for i in s) for k in range(4)]; inb=False
                    for I in combinations(range(V),3):
                        w=normal([Q[i] for i in I]); e=[sg(sum(a*b for a,b in zip(w,q))) for q in Q]
                        if (min(e)>=0 or max(e)<=0) and sum(a*b for a,b in zip(w,z))==0: inb=True
                    assert inb
                C['remark ok']+=1
            if two and not good:
                # refine: exact enumeration on many points near every triangle, both sides
                two=cover(T,Q,o,400)<={(1,1),(0,0)}
                C['resampled']+=1
                nf=0
                for I in combinations(range(V),3):
                    w=normal([Q[i] for i in I]); e=[sg(sum(a*b for a,b in zip(w,q))) for q in Q]
                    if (min(e)>=0 or max(e)<=0) and I not in S: nf+=1
                C['not good, two layers, hull facet missing in K',two,nf>0]+=1
            C['r4 half',good,'cov two layers',two]+=1
print(C)
