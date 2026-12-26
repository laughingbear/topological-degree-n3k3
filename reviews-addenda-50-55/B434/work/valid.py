# real 2-neighborly shapes, integer coordinates, random integer vectors: test encodings
import random
from itertools import combinations
import sat
from sat import psort
def det(M):  # Bareiss
    M=[r[:] for r in M];n=len(M);s=1;p=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k];s=-s;break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
random.seed(11);stat={}
def shape(V):
    K=1000
    X=[[K*(-1+2*t/(V-1))**j*(1,1,1,1)[j-1] for j in (1,2,3,4)] for t in range(V)]
    X=[[int(1000*a) for a in r] for r in X]
    def orient(X): return {T:sg(det([[1]+X[i] for i in T])) for T in combinations(range(V),5)}
    G=orient(X);acc=0
    for step in range(400):
        v=random.randrange(V);Y=[r[:] for r in X];amp=10**random.uniform(4,6)
        Y[v]=[int(a+random.gauss(0,amp)) for a in X[v]]
        H=dict(G)
        for T in G:
            if v in T: H[T]=sg(det([[1]+Y[i] for i in T]))
        if 0 in H.values(): continue
        if all(sum((-1)**i*H[S[:i]+S[i+1:]]>0 for i in range(6))==3 for S in combinations(range(V),6) if v in S):
            acc+=H!=G;X,G=Y,H
    stat['type changes']=stat.get('type changes',0)+acc
    return X,G
def gs(G,t):
    a,e=psort(t);return e*G[a]
import sys,time
t0=time.time()
while time.time()-t0<float(sys.argv[1]):
    V=random.choice((11,12))
    X,G=shape(V);w=[[random.randint(-99,99) for _ in range(4)] for _ in X]
    C={T:sg(det([w[i] for i in T])) for T in combinations(range(V),4)}
    if 0 in C.values(): continue
    def beyond(T): # both sides
        a=[x for x in range(V) if x not in T and gs(G,T+(x,))>0];b=[x for x in range(V) if x not in T and x not in a]
        return {1:a,-1:b}
    fac=[T for T in combinations(range(V),4) if min(map(len,beyond(T).values()))==0]
    assert len(fac)==V*(V-3)//2
    edges=list(combinations(range(V),2));random.shuffle(edges)
    lk=lambda e:[tuple(x for x in T if x not in e) for T in fac if e[0] in T and e[1] in T]
    deg={e:len(lk(e)) for e in edges}
    edges=[e for e in edges if 6<=deg[e]<=8 and V>=deg[e]+4][:3]+[e for e in edges if deg[e]==5][:1]
    for e in edges:
        k=deg[e]
        if not 5<=k<=8 or V<k+4: continue
        if random.random()<.5:e=e[::-1]
        L=[set(x) for x in lk(tuple(sorted(e)))]
        ring=list(L[0])
        while len(ring)<k:
            ring.append(next(x for l in L if ring[-1] in l for x in l if x not in ring))
        if gs(G,(e[0],e[1],ring[0],ring[1],ring[2]))<0: ring.reverse()
        wd=''.join('P' if deg[tuple(sorted((e[0],c)))]==3 else 'Q' if deg[tuple(sorted((e[1],c)))]==3 else 'O' for c in ring)
        out=[x for x in range(V) if x not in e and x not in ring]
        random.shuffle(out);m=sat.M(wd,99,());m.rules=('i','ii','iii','iv')
        nm=list(e)+ring+[out[0]]     # named -> real
        # assumption: all g and chi real, and N real
        ass=[m.var[('g',a)]*gs(G,tuple(nm[i] for i in a)) for a in combinations(m.pts,5)]
        ass+=[m.chi(a)*gs(C,tuple(nm[i] for i in a)) for a in combinations(m.pts,4)]
        for T in m.facts:
            RT=tuple(nm[i] for i in T);b=beyond(RT)
            for s in (1,-1):
                ass.append(m.N(T,s)*(1 if all(x in nm for x in b[s]) else -1))
        ok=m.main.solve(assumptions=ass)       # geometry, GP, facets, fans, no rules
        # every further corner obeys the r-model
        ok2=all(m.rs.solve(assumptions=[l for l in ass if abs(l) in {m.var[('g',a)] for a in combinations(m.pts,5)}]+[m.g(a+(m.R,))*gs(G,tuple(nm[i] for i in a)+(o,)) for a in combinations(m.pts,4)]) for o in out[1:])
        # rules: clause broken iff direct computation says so
        before=len(m.proofcl);av={abs(l):l>0 for l in ass};nr=0
        for T in m.facts:
            RT=tuple(nm[i] for i in T);b=beyond(RT)
            for s in (1,-1):
                before=len(m.proofcl)
                m.main=type('D',(),{'add_clause':lambda self,c:None})()
                m.rulecl(T,s)
                broken=any(not any(av[abs(l)]==(l>0) for l in cl) for cl in m.proofcl[before:])
                # direct: from determinants & barycentric/outward tests
                bad=False
                if all(x in nm for x in b[s]):
                    B=b[s]
                    cen=[x for x in range(V) if x not in RT and x not in B]
                    def outw(F,inn): # sign of tetra F, inner point inn, outward orientation: det(X_F..,inn)*det(w_F)
                        return sg(det([[1]+X[i] for i in F]+[[1]+X[inn]]))*sg(det([w[i] for i in F]))
                    if B or cen:
                        sT=outw(RT,cen[0]) if cen else -outw(RT,B[0])
                        if not B and sT<0: bad=True
                        for v in B:
                            five=RT+(v,)
                            np=sum(outw(tuple(y for y in five if y!=z),z)>0 for z in five)
                            if len(B)==1 and np not in(1,5): bad=True
                            if np%2==0: bad=True
                        neg=0;W=[w[i] for i in RT];d=sg(det(W))
                        for i in range(4): neg+=sg(det(W[:i]+[w[nm[m.G]]]+W[i+1:]))*d<0
                        if (sT>0)!=(neg%2==0): bad=True
                stat['rules']=stat.get('rules',0)+1;stat['brk']=stat.get('brk',0)+broken
                if broken!=bad: stat['RULE MISMATCH']=stat.get('RULE MISMATCH',0)+1
        kk=1;key=('ok' if ok and ok2 else 'BAD',k,'marks' if wd!='O'*k else 'none');stat[key]=stat.get(key,0)+1
    print(stat,flush=True)

