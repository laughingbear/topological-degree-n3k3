import time,numpy as np
from my import *
from real import test,pts
from fractions import Fraction
t0=time.time()
pg={10:39,11:48,12:58,13:70,14:81,15:93,16:108,17:119,18:135,19:141,20:152,21:163,22:170,23:187,24:195,25:208,26:218,27:226,28:235,29:243,30:251,31:264,32:273,33:281,34:289}
for a,b in((16,23),(25,34),(10,18),(12,18),(10,16),(18,34)):
    x=range(a,b+1); print('slope',a,b,round(np.polyfit(x,[pg[i] for i in x],1)[0],2))
# disjoint triangles by local search (1-out swaps with plateau)
def local(tri,T,seed=0):
    R=random.Random(seed);L=list(tri);E={f:[(f[0],f[1]),(f[0],f[2]),(f[1],f[2])] for f in L};own={};S=set();best=0;tabu={}
    t=time.time();it=0
    while time.time()-t<T:
        it+=1; f=L[int(R.random()*len(L))]
        if f in S or tabu.get(f,0)>it: continue
        c={own[e] for e in E[f] if e in own}
        if len(c)<=1 or (len(c)==2 and R.random()<.0003):
            for g in c:
                S.remove(g); tabu[g]=it+len(L)*2
                for e in E[g]: del own[e]
            S.add(f)
            for e in E[f]: own[e]=f
            best=max(best,len(S))
    assert all(len(set(E[f]))==3 for f in S) and len(own)==3*len(S)
    return best
want=dict(zip([10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,48],[13,16,18,21,24,27,32,36,36,41,47,50,54,57,60,63,66,69,72,75,78,81,86,88,90,95,99,103,80,96]))
P32=None
for hd,P in load('BEST-shapes.txt'):
    V=len(P)
    if V==32:P32=P
    if V in want:
        F=hull(P,range(V)); tri=certify(P,range(V),F); g=local(tri,6); print('disj',V,'page',want[V],'mine',g,'OK' if g>=want[V] else 'NOT REACHED',flush=True)
# sewing
P=list(P32);F=hull(P,range(32));bb=273;out=[]
while len(P)<48:
    V=len(P);d=degs(F);cand=[]
    for (x,y),k in d.items():
        if k!=V-2: continue
        for f in F:
            if x in f and y in f: cand.append((x,y,f))
    best=None
    for x,y,f in cand:
        o=[i for i in f if i not in(x,y)]
        # combinatorial: vis = facets on edge except f ; new complex
        vis=[g for g in F if x in g and y in g and g!=f]; cnt=defaultdict(int)
        for g in vis:
            for r in itertools.combinations(g,3):cnt[r]+=1
        vs=set(vis);G=[g for g in F if g not in vs]+[tuple(sorted(r+(V,))) for r,k in cnt.items() if k==1]
        b=beta(G)
        if best is None or b>best[0]: best=(b,x,y,f)
    b,x,y,f=best
    if V<37:   # exact point
        h=[sum(n[t] for n in F.values()) for t in range(5)]
        S=[sum(Fraction(p[t],dot(h,p)) for p in P)/V for t in range(5)]
        aff=[[Fraction(c,dot(h,p)) for c in p] for p in P]
        m=[(aff[x][t]+aff[y][t])/2 for t in range(5)]; ctr=[sum(aff[i][t] for i in f)/4 for t in range(5)]
        q=None
        for e1 in range(4,400,8):
            y0=[ctr[t]-(S[t]-ctr[t])/2**e1 for t in range(5)]
            for e2 in range(4,600,8):
                z=[m[t]+(m[t]-y0[t])/2**e2 for t in range(5)]
                neg={g for g,n in F.items() if dot(n,z)<0}
                if neg=={g for g in F if x in g and y in g and g!=f}: q=z;break
            if q:break
        if not q: print('no point');break
        L=1
        for z in q: L=L*z.denominator//math.gcd(L,z.denominator)
        P.append(tuple(int(z*L) for z in q)); F=hull(P,range(V+1)); certify(P,range(V+1),F); assert beta(F)==b; kind='exact'
    else:
        P.append(None); vis={g for g in F if x in g and y in g and g!=f}; cnt=defaultdict(int)
        for g in vis:
            for r in itertools.combinations(g,3):cnt[r]+=1
        F={**{g:0 for g in F if g not in vis},**{tuple(sorted(r+(V,))):0 for r,k in cnt.items() if k==1}}; kind='list'
    out.append((V+1,b,kind)); 
print('sewn',out,round(time.time()-t0))
