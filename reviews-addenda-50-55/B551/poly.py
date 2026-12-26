# END TO END on real convex shapes: S in 4-space, m corners in a 2-plane E, the rest free. qhull proposes, integers decide.
import random,sys,time
from fractions import Fraction as F
from itertools import combinations, permutations
import numpy as np
from scipy.spatial import ConvexHull
from collections import defaultdict,Counter
def det(M):
    M=[list(r) for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1]
def normal(rows): # 4 vectors in Z^5 -> normal
    return [(-1)**i*det([[r[j] for j in range(5) if j!=i] for r in rows]) for i in range(5)]
tot=Counter()
def pairs_check(mem,V,v,lam,l,tau):
    # Step 0 (iii): d = y_s - y_t vanishes at v, right signs, and the hub order is the order of tau up to ONE global direction
    for m1,m2 in list(combinations(mem,2))[:300]:
        if m1[0]==m2[0]: continue
        if m1[0]>m2[0]: m1,m2=m2,m1
        d=[a-b for a,b in zip(m1[3],m2[3])]; assert sum(a*b for a,b in zip(d,v))==0
        val=lambda z:sum(a*b for a,b in zip(d,V[z]))
        for c in m1[1:3]: assert val(c)==0 if c in m2[1:3] else val(c)<0
        for c in m2[1:3]: assert c in m1[1:3] or val(c)>0
        # on hubs d = x*tau - chi after scaling by l>0
        zs=list(tau)[:3]; L=[F(val(z))/l(z) for z in zs]; 
        x=(L[1]-L[0])/(tau[zs[1]]-tau[zs[0]]); assert x>0 and L[2]-L[0]==x*(tau[zs[2]]-tau[zs[0]])
        tot['pairs checked (step 0, no crossing)']+=1
def shape(m,k,mode,rng):
    N=300
    X=[]
    if mode=='inside': cz=(0,0)
    else: cz=None
    for i in range(m):
        a=rng.uniform(0,6.283); X.append((round(N*np.cos(a)),round(N*np.sin(a)),0,0))
    Z=[]
    for i in range(k):
        g=[rng.gauss(0,1) for _ in range(4)]
        if mode=='flatish': g[0]*=.4; g[1]*=.4
        if mode=='far': g[2]*=.25;g[3]*=.25
        l=sum(x*x for x in g)**.5; r=N
        z=[round(r*x/l) for x in g]
        if mode=='touch': z[3]=abs(z[3])+1
        Z.append(tuple(z))
    pts=list(dict.fromkeys(X+Z)); return pts
def run(seed,m,k,mode):
    rng=random.Random(seed); pts=shape(m,k,mode,rng)
    try: H=ConvexHull(np.array(pts,float))
    except Exception: return
    V=[(1,)+p for p in pts]
    # exact facets
    fac=[]
    for f in H.simplices:
        n=normal([V[i] for i in f]); vals=[sum(a*b for a,b in zip(n,v)) for v in V]
        if all(x>=0 for x in vals): pass
        elif all(x<=0 for x in vals): n=[-x for x in n]; vals=[-x for x in vals]
        else: tot['bad facet']+=1; continue
        if sum(x==0 for x in vals)!=4: tot['nonsimplex facet']+=1; continue
        fac.append((sorted(f),n))
    tri=defaultdict(list)
    for f,n in fac:
        for t in combinations(f,3): tri[t].append(n)
    y={}
    for t,ns in tri.items():
        if len(ns)<2: continue
        w=[sum(c) for c in zip(*ns)]; vals=[sum(a*b for a,b in zip(w,v)) for v in V]
        if [i for i,x in enumerate(vals) if x==0]==list(t) and min(vals)>=0: y[t]=w
    hv=set(int(z) for z in H.vertices); inE={i for i in hv if V[i][3]==0 and V[i][4]==0}
    one={t:w for t,w in y.items() if len(set(t)&inE)==1}
    if len(inE)<4: return
    # polygon edge x0x1
    X=list(inE); edge=None
    for a,b in combinations(X,2):
        c=[det([V[a][:3],V[b][:3],V[z][:3]]) for z in X if z not in(a,b)]
        if all(x>0 for x in c): edge=(a,b);break
        if all(x<0 for x in c): edge=(b,a);break
    a,b=edge; s=F(rng.randint(5000,40000),17011); v=[V[a][i]+s*V[b][i] for i in range(5)]
    l=lambda z:det([V[a][:3],V[b][:3],V[z][:3]])
    # coordinates of R^5/v: (c3,c4 = V3,V4 directions u) ; hub plane coordinates: l and l2 with l2(v)=0
    g0=[1,F(rng.randint(-99,99),7),F(rng.randint(-99,99),7)]; lam=lambda z:(v[1]*g0[2]-v[2]*g0[1])*V[z][0]+(v[2]*g0[0]-v[0]*g0[2])*V[z][1]+(v[0]*g0[1]-v[1]*g0[0])*V[z][2]   # det(v,g0,z)
    # hubs: tau = lam/l. general s: distinct
    tau={z:F(lam(z))/l(z) for z in X if z not in(a,b)}
    assert len(set(tau.values()))==len(tau)
    mem=[]
    for t,w in one.items():
        h=(set(t)&inE).pop()
        if h in(a,b): tot['dropped x0,x1']+=1; continue
        p,q=[z for z in t if z!=h]; yv=sum(F(c)*d for c,d in zip(w,v)); assert yv>0
        mem.append((tau[h],p,q,[c/yv for c in w]))
    tot['members']+=len(mem)
    H_=defaultdict(set); T=defaultdict(set)
    for t,p,q,_ in mem: H_[p].add(t);H_[q].add(t);T[frozenset((p,q))].add(t)
    u=lambda c:(V[c][3],V[c][4]); cr=lambda a,b:u(a)[0]*u(b)[1]-u(a)[1]*u(b)[0]
    pairs_check(mem,V,v,lam,l,tau)
    cor=sorted(H_)
    # all ordered quadruples p,p',q',q in one half plane in this order
    adj=defaultdict(set)
    for k_ in T: x_,y_=tuple(k_); adj[x_].add(y_);adj[y_].add(x_)
    pr=lambda a,b:T.get(frozenset((a,b)),())
    for p in cor:
        for q in adj[p]:
            if not cr(p,q)>0: continue
            for p1 in adj[q]:
                if not(cr(p,p1)>0 and cr(p1,q)>0): continue
                for q1 in adj[p]:
                    if not(cr(p1,q1)>0 and cr(q1,q)>0): continue
                    for e in pr(p,q):
                        for A in pr(p1,q):
                            for B in pr(p,q1):
                                if len({e,A,B})<3: continue
                                tot['(e,A,B)']+=1
                                hp,hq=H_[p1],H_[q1]
                                inc=lambda hs,s:any(h<s for h in hs) and any(h>s for h in hs)
                                R=inc(hp,e) and inc(hp,B) and inc(hq,e) and inc(hq,A)
                                if (e<A)==(e<B):
                                    tot['same side']+=1
                                    lo,hi=(e,min(A,B)) if e<A else (max(A,B),e)
                                    g=any(lo<x<hi for x in hp); h=any(lo<x<hi for x in hq)
                                    tot['same side, both have gap hubs']+=g and h
                                    if R: tot['same side, all R2 hubs']+=1
                                    if R and g and h: tot['VIOLATION N']+=1
                                elif R: tot['opposite sides, all R2 hubs']+=1
                                for O in pr(p1,q1):
                                    if O in(e,A,B): continue
                                    if min(A,B)<O<max(A,B) and min(A,B)<e<max(A,B):
                                        tot['O between']+=1
                                        far=A if (O<e)==(B<e) else B
                                        lo,hi=min(e,far),max(e,far)
                                        # corner whose hub is asked: V,W: p' if far==B ; q' if far==A
                                        hs=hp if far==B else hq
                                        if any(lo<x<hi for x in hs): tot['VIOLATION step4']+=1
t0=time.time(); seed=int(sys.argv[1]); lim=float(sys.argv[2])
i=0
while time.time()-t0<lim:
    mode=('inside','flatish','far','touch')[i%4]; rng=random.Random(i)
    run(seed*100000+i,rng.choice((8,12,16)),rng.choice((8,12,16,20)),mode); i+=1
print("shapes",i); 
for k,v in sorted(tot.items()): print(f"{k:40s}{v}")
