# B641: independent exact test of Section "Facets that are not simplices"
import itertools as I, random, sys, math
from fractions import Fraction as Fr
import numpy as np
random.seed(641)
def det(M):
    n=len(M)
    if n==1:return M[0][0]
    if n==2:return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n) if M[0][j])
def normal(vs):  # vs: d-1 vectors in Z^d
    d=len(vs)+1
    return [(-1)**j*det([list(r[:j])+list(r[j+1:]) for r in vs]) for j in range(d)]
def facets(P):
    """exact brute force hull; returns facet vertex sets (all points assumed; non-vertices reported)"""
    d=len(P[0]);n=len(P);out=set();done=set()
    big=max(abs(x) for p in P for x in p)>2000
    A=None if big else np.array(P,dtype=np.int64)
    for S in I.combinations(range(n),d):
        if any(set(S)<=f for f in out): continue
        p=P[S[0]]
        nv=normal([[a-b for a,b in zip(P[s],p)] for s in S[1:]])
        if not any(nv): continue
        if big: vals=[sum(a*(x-y) for a,x,y in zip(nv,q,p)) for q in P]; lo,hi=min(vals),max(vals)
        else: v=(A-A[S[0]])@np.array(nv,dtype=np.int64); lo,hi=v.min(),v.max(); vals=v
        if lo>=0 or hi<=0: out.add(frozenset(i for i in range(n) if vals[i]==0))
    return out
def verts_only(P):
    P=sorted(set(map(tuple,P)));F=facets(P);n=len(P)
    keep=[i for i in range(n) if any(i in f for f in F) and frozenset.intersection(*[f for f in F if i in f])=={i}]
    if len(keep)<n: return verts_only([P[i] for i in keep])
    return P,F
def twofaces(F,Q): return {Q&R for R in F if R!=Q and len(Q&R)>=3}
def edges_of(Q,T): # T 2-faces of Q
    return {a&b for a,b in I.combinations(T,2) if len(a&b)==2}
def pull(F,w):
    out={f for f in F if w not in f}
    for Q in F:
        if w in Q:
            for G in twofaces(F,Q):
                if w not in G: out.add(G|{w})
    return out
def isface(F,s):
    C=[f for f in F if s<=f]
    return bool(C) and frozenset.intersection(*C)==s
def tau(Q,E,H):
    good=[]
    for e in E:
        for v in Q-e:
            x,y=e
            if ((e in H)+(frozenset((v,x)) in H)+(frozenset((v,y)) in H))!=1: good.append((v,e))
    return good
cnt=dict(poly=0,orders=0,P2=0,P3=0,tau=0,geom=0,ineq=0,lemsets=0,threepoly=0)
def vol3(P,T):
    a,b,c,d=[P[i] for i in T]
    M=[[x-y for x,y in zip(q,a)] for q in (b,c,d)]
    return [det([r[:j]+r[j+1:] for r in M]) for j in range(4)]  # normal vector, 6*vol up to const
def runpoly(name,P,orders=6,geom=False):
    P,F=verts_only(P); n=len(P); cnt['poly']+=1
    nons=[Q for Q in F if len(Q)>4]
    T={Q:twofaces(F,Q) for Q in F}; E={Q:edges_of(Q,T[Q]) for Q in F}
    for Q in F: assert len(Q)-len(E[Q])+len(T[Q])==2,(name,Q)
    allE=set().union(*E.values())
    for e in allE: assert isface(F,e)
    deg={e:sum(e<=f for f in F) for e in allE}
    tris={t for Q in F for t in T[Q] if len(t)==3}
    assert sum(len(Q)-3 for Q in F)<=n*(n-3)//2; assert sum(map(len,E.values()))<=3*n*n
    for Q in F:
        lemma(Q,E[Q],25)
        for R in F:   # pairs in Q being edges of P are edges of Q
            pass
        for p in I.combinations(Q,2):
            p=frozenset(p); assert (p in allE)==(p in E[Q])
            if p not in allE: assert sum(p<=f for f in F)<=2
    for o in range(orders):
        order=list(range(n)); random.shuffle(order); pos={v:i for i,v in enumerate(order)}
        G=set(F)
        if geom and o==0: pts=[tuple(map(Fr,p)) for p in P]
        for w in order:
            if geom and o==0:
                c=[sum(p[k] for p in pts)/n for k in range(4)]; dl=Fr(1,16)
                planes=[]
                for f in G:
                    S=next(S for S in I.combinations(f,4) if any(normal([[a-b for a,b in zip(pts[s],pts[S[0]])] for s in S[1:]])))
                    nv=normal([[a-b for a,b in zip(pts[s],pts[S[0]])] for s in S[1:]])
                    ev=lambda q,nv=nv,p=pts[S[0]]:sum(a*(x-y) for a,x,y in zip(nv,q,p))
                    planes.append((f,ev,ev(c)))
                while True:
                    q=tuple(x+dl*(x-y) for x,y in zip(pts[w],c))
                    if all((ev(q)*s<0) if w in f else (ev(q)*s>0) for f,ev,s in planes): break
                    dl/=16
                pts[w]=q
            G2=pull(G,w)
            for f in G2:
                if w in f:
                    assert (f-{w}) in twofaces(G2,f) and all(len(t)==3 for t in twofaces(G2,f) if w in t)
            G=G2
            if geom and o==0:
                L=math.lcm(*[x.denominator for p in pts for x in p])
                assert facets([tuple(int(x*L) for x in p) for p in pts])==G,(name,'geom'); cnt['geom']+=1
        assert all(len(f)==4 for f in G) and set().union(*G)==set(range(n)); cnt['orders']+=1
        assert len(G)<=n*(n-3)//2
        G=set(G); byTri={}
        Gt={frozenset(t) for f in G for t in I.combinations(f,3)}; Ge={frozenset(t) for f in G for t in I.combinations(f,2)}
        assert allE<=Ge and tris<=Gt; cnt['P2']+=len(allE)+len(tris)
        used=0
        for Q in F:
            inn=[f for f in G if f<=Q]; used+=len(inn); assert len(inn)>=len(Q)-3
            assert set().union(*inn)==Q
            # volume: cells cover Q exactly
            v=min(Q,key=pos.get); 
            for e in E[Q]:
                if v not in e: assert e|{v} in Gt; cnt['P3']+=1
        assert used==len(G)
        for D in (3,4,5,6,8):
            H={e for e in allE if deg[e]>=D}; assert len(H)*D<=3*n*n
            t2=[t for t in Gt if sum(frozenset(p) in H for p in I.combinations(t,2))>=2]
            assert len(t2)<=6*len(H)
            Q0=[];bad=0;hit=0
            tt={}
            for Q in nons:
                g=tau(Q,E[Q],H); assert g; v,e=g[0]; t=e|{v}; tt[Q]=t; cnt['tau']+=1
                if v==min(Q,key=pos.get): assert t in Gt
                if t in Gt:
                    hit+=1; k=sum(frozenset(p) in H for p in I.combinations(t,2)); assert k!=1
                    if k>=2: bad+=1
                    else: Q0.append((Q,t))
            from collections import Counter
            if tt: assert max(Counter(tt.values()).values())<=2
            assert bad<=12*len(H)
            rest=list(Q0); fam=[]
            while rest:
                Q,t=rest[0]; fam.append(t); k=len(rest)
                rest=[(R,s) for R,s in rest if len(s&t)<2]; assert k-len(rest)<=3*D-5
            assert all(len(a&b)<2 for a,b in I.combinations(fam,2)) and all(f in Gt for f in fam)
            assert len(Q0)<=(3*D-5)*len(fam); cnt['ineq']+=1
    print(name,'n',n,'facets',len(F),'non-simplex',len(nons),'sizes',sorted(set(map(len,F))),flush=True)
def lemma(Q,E,k):
    if len(Q)<5: return
    cnt['threepoly']+=1; E=list(E)
    if len(E)<=12: sets=(set(e for i,e in enumerate(E) if m>>i&1) for m in range(1<<len(E)))
    else:
        sets=[set(),set(E)]
        for _ in range(k):
            p=random.random(); sets.append({e for e in E if random.random()<p})
            random.shuffle(E); M=[];u=set()      # random maximal matching: the dangerous case
            for e in E:
                if not e&u: M.append(e); u|=e
            sets.append(set(M)); sets.append(set(M[:random.randint(0,len(M))]))
    for H in sets:
        assert tau(Q,E,H); cnt['lemsets']+=1
ngon={3:[(0,0),(1,0),(0,1)],4:[(0,0),(1,0),(0,1),(1,1)],5:[(0,0),(2,0),(3,1),(2,2),(0,1)],6:[(0,0),(1,0),(2,1),(2,2),(1,2),(0,1)],7:[(0,0),(1,0),(3,1),(4,3),(3,4),(1,3),(0,1)]}
g=[]
for a,b in [(3,3),(3,4),(4,4),(3,5),(4,5),(5,5),(6,6),(3,7),(4,6)]: g.append((f'duoprism{a}x{b}',[p+q for p in ngon[a] for q in ngon[b]]))
for n in (6,8,10,12): g.append((f'cyclic{n}',[(t,t*t,t**3,t**4) for t in range(-(n//2),n-n//2)]))
g.append(('24cell',[tuple(s if k==i else t if k==j else 0 for k in range(4)) for i,j in I.combinations(range(4),2) for s in(1,-1) for t in (1,-1)]))
g.append(('hypersimplex5,2',[tuple(v[:4]) for v in I.product((0,1),repeat=5) if sum(v)==2]))
g.append(('rect16',[tuple(s if k==i else 0 for k in range(4)) for i in range(4) for s in(1,-1)]))
cube3=list(I.product((0,1),repeat=3)); 
g.append(('pyr cube',[c+(0,) for c in cube3]+[(0,0,0,1)]))
g.append(('bipyr cube',[tuple(2*x for x in c)+(0,) for c in cube3]+[(1,1,1,1),(1,1,1,-1)]))
cu=[(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0)]; cubo=[tuple(p[(k+r)%3] for k in range(3)) for p in cu for r in range(3)]
g.append(('pyr cubocta',[c+(0,) for c in cubo]+[(0,0,0,1)])); g.append(('prism cubocta',[c+(h,) for c in cubo for h in (0,1)]))
moment=[(t,t*t,t**3) for t in range(-6,7)]
g.append(('huge facet cyc3 pyr',[p+(0,) for p in moment]+[(0,20,0,1)]))
bip=[(0,0,0),(3,0,0),(0,3,0),(1,1,1),(1,1,-1)]
g.append(('prism over bipyr',[p+(h,) for p in bip for h in (0,1)])); g.append(('bipyr over bipyr',[p+(0,) for p in bip]+[(1,1,0,1),(1,1,0,-1)]))
g.append(('lifted grid 3x3x3',[(x,y,z,x*x+y*y+z*z) for x,y,z in I.product(range(3),repeat=3)]))
def rnd(k,box,lift=False):
    while 1:
        if lift: S={(x,y,z,x*x+y*y+z*z) for x,y,z in (tuple(random.randrange(3) for _ in range(3)) for _ in range(k))}
        else: S={tuple(random.randint(0,box) for _ in range(4)) for _ in range(k)}
        S=sorted(S)
        if len(S)>5 and any(det([[a-b for a,b in zip(q,S[0])] for q in T]) for T in I.islice(I.combinations(S[1:],4),3000)): return S
if __name__=='__main__':
    for nm,P in g: runpoly(nm,P,orders=8,geom=len(P)<=10)
    for i in range(40): runpoly(f'rand01_{i}',rnd(random.randint(8,14),1),5,geom=i<12)
    for i in range(40): runpoly(f'rand012_{i}',rnd(random.randint(9,20),2),4,geom=i<6)
    for i in range(25): runpoly(f'lift_{i}',rnd(random.randint(9,24),2,True),4)
    # many more 3-polytopes for the Lemma
    for i in range(400):
        S={tuple(random.randint(0,3) for _ in range(3)) for _ in range(random.randint(5,16))}
        S=sorted(S)
        if len(S)<5 or not any(det([[a-b for a,b in zip(q,S[0])] for q in T]) for T in I.combinations(S[1:],3)): continue
        P,F=verts_only(S)
        E={a&b for a,b in I.combinations(F,2) if len(a&b)==2}
        assert len(P)-len(E)+len(F)==2
        lemma(frozenset(range(len(P))),E,40)
    # exact probability by all orders, small case
    print(cnt)
