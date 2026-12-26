# control on real shapes: clauses of my.py against direct computation with outward normals (whole numbers)
from real import *
import my
from my import Model, Solver, gp, split33, side
from collections import Counter
def real_faces(P,W,S):   # direct: sign of every face of the simplex S: outward orientation times determinant of the vectors
    r={}
    for x in S:
        a,b,c,d=[y for y in S if y!=x]
        out=[P[a][i]-P[x][i] for i in range(4)]
        o=sg(det([[P[y][i]-P[a][i] for i in range(4)] for y in(b,c,d)]+[out]))
        r[x]=-o*sg(det([W[y] for y in(a,b,c,d)]))
    return r
rng=random.Random(77); st=Counter(); conv=None
shapes=[]
while len(shapes)<10:
    P=grow(rng.choice([8,9,10,11]),rng,1500)
    if P: shapes.append(P)
shapes+=[cyc(n,rng) for n in(8,9,10,11)]
for P in shapes:
    N=len(P); chi=chi_of(P); sd=sides(chi,N); K={T for T,(a,b) in sd.items() if not a or not b}
    links={}
    for e in C(range(N),2):
        adj=defaultdict(list)
        for T in K:
            if set(e)<=set(T):
                x,y=[c for c in T if c not in e]; adj[x].append(y); adj[y].append(x)
        o=[min(adj)]; o.append(adj[o[0]][0])
        while len(o)<len(adj): o.append(next(y for y in adj[o[-1]] if y!=o[-2]))
        links[e]=o
    es=[e for e in links if 4<=len(links[e])<=7]
    for e in rng.sample(es,min(4,len(es))):
        c=links[e]; k=len(c); p,q=e if rng.random()<.5 else e[::-1]
        name=lambda c:c+[p,q]
        def X(L,S): # chi of an ordered list of real corners
            return chi[tuple(sorted(S))]*(-1)**my.inv(S)
        if X(None,[p,q]+c[:3])<0: c=c[::-1]
        full=rng.random()<.6; par=rng.random()<.5
        sub=c if full or k==4 else sorted(rng.sample(range(k),k-1)); 
        if sub is not c: sub=[c[i] for i in sub]
        n=len(sub); others=[w for w in range(N) if w not in sub and w not in(p,q)]
        if par and not others: par=False
        m=Model(n,par); lab=sub+[p,q]; g=None
        if par: g=rng.choice(others); lab=lab+[g]
        else: lab=lab+[None]
        idx={w:i for i,w in enumerate(lab) if w is not None}
        geo0=len(m.F); rules=[]        # objects of the real star with all corners named
        def frz(T): return tuple(sorted(idx[w] for w in T))
        def geom(T,B): m.fact(frz(T),{idx[w] for w in B},sign=False); rules.append((T,B))
        S=set(sub)
        for T,(a,b) in sd.items():
            for B in(a,b):
                if B=={p,q} and set(T)<=S:
                    t=sorted(T,key=c.index); f=[frozenset([q])in sd[tuple(sorted((p,)+u))] for u in[(t[0],t[1],t[2])]][0]
                    # does fan q (p+t, only q beyond) see side t0t2? decided from the real orientation of the six points
                    m6=dict(zip(sorted(t+[p,q]),split6(chi,tuple(sorted(t+[p,q])))))
                    a_,b_,c_,d_=t if m6[t[0]]==m6[p] else t[1:]+t[:1]
                    m.node(*[idx[w] for w in(a_,b_,c_,d_)]) ; st['ball tetrahedra']+=1
                if (B=={p} and q in T or B=={q} and p in T) and set(T)-{p,q}<=S: geom(T,B); st['fan']+=1
                if not B and set(T)<=S|{p,q} and set(T)&{p,q}: geom(T,B); st['surface']+=1
        for rep in range(4):
            W=[[rng.randint(-50,50) for _ in range(4)] for _ in range(N)]
            if rep==0: W=[list(x) for x in P]; W=[[(-1)**i*1]+[(-1)**i*(3*i+1)**j for j in(1,2,3)] for i in range(N)]
            D=D_of(W)
            if 0 in D.values(): continue
            val={}
            for key,v in m.V.m.items():
                kind,I=key[0],key[1]
                if kind=='l' : continue
                L=[lab[i] if i<len(lab) else None for i in I]
                if None in L: continue
                val[v]=(X(None,L) if kind=='c' else D[tuple(sorted(L))]*(-1)**my.inv(L))>0
            for key,v in m.V.m.items():
                if key[0]=='l':
                    x=lab[key[2]] ; Sx=[lab[i] for i in key[1]]
                    rf=real_faces(P,W,sorted(Sx)); val[v]=rf[x]>0
            T_=lambda x:val[abs(x)]==(x>0)
            sat=lambda cl:any(T_(x) for x in cl)
            if conv is None:   # one global sign, fixed once on the first five corners of the first shape; everything later is a test
                S0=(0,1,2,3,4); conv=real_faces(P,W,S0)[0]*lam(chi,D,S0)[0]; print('global sign convention',conv)
            if conv<0:
                for key,v in m.V.m.items():
                    if key[0]=='l': val[v]=not val[v]
            bad=[cl for cl in m.F if not sat(cl)]
            # the ball's own product rule is the only sign rule put into m.F by node()
            nodeclauses=[cl for T,B in m.facts if len(B)==2 and min(T)<n and max(T)<n for cl in m.rule(T,B)+(m.prod(T,m.g) if par else [])]
            nb=set(map(tuple,nodeclauses)); assert all(tuple(cl) in nb for cl in bad); st['geometry clauses true']+=len(m.F)-len(nodeclauses)
            balls=[(tuple(lab[i] for i in T),{p,q}) for T,B in m.facts if len(B)==2]
            # every (T, B): rule broken <=> direct computation says so
            nam=set(sub)|{p,q}
            for T,(a,b) in sd.items():
                if not set(T)<=nam: continue
                for B in(a,b):
                    if not B<=nam or len(B)==N-4: continue
                    Bi={idx[w] for w in B}
                    if not Bi and False: continue
                    broken=not all(sat(cl) for cl in m.rule(frz(T),Bi))
                    if not B:
                        w=next(w for w in range(N) if w not in T); direct=real_faces(P,W,sorted(T+(w,)))[w]*conv<0
                    else:
                        direct=False
                        for v in B:
                            r=real_faces(P,W,sorted(T+(v,))); ps=[x for x in r if r[x]*conv>0]
                            if len(B)==1: direct|=not(len(ps)==5 or len(ps)==1 and ps[0]!=v)
                            else: direct|=len(ps)%2==0
                    assert broken==direct; st['rule level %s broken=%s'%(min(len(B),3),broken)]+=1
                    if par and g not in B:
                        br=not all(sat(cl) for cl in m.prod(frz(T),m.g))
                        # direct parity: sign of T on the shape without B, against number of negative coefficients of C_g
                        w=next(w for w in range(N) if w not in T and w not in B); s=real_faces(P,W,sorted(T+(w,)))[w]*conv
                        base=det([W[y] for y in T]); neg=0
                        for i in range(4):
                            M=[W[y] for y in T]; M[i]=W[g]; neg+=(det(M)*base<0)
                        assert br==((s>0)!=(neg%2==0)); st['parity for g broken=%s'%br]+=1
            if rep==0:   # second model: statements about every other corner
                Rc=gp(m.V,'c',5,m.named+[m.r],need=m.r)+split33(m.V,m.named+[m.r],need=m.r)+m.R
                out=[w for w in range(N) if w not in nam]
                for w in out:
                    lab2=lab+[None]*(m.r+1-len(lab)); lab2[m.r]=w; vv={}
                    for key,v in m.V.m.items():
                        if key[0]=='c':
                            L=[lab2[i] for i in key[1]]
                            if None not in L: vv[v]=X(None,L)>0
                    for cl in Rc: assert any(vv[abs(x)]==(x>0) for x in cl)
                    st['clauses about any other corner true']+=len(Rc)
                Q=Solver('minisat22',bootstrap_with=Rc)
                ass=[v if val[v] else -v for key,v in m.V.m.items() if key[0]=='c' and max(key[1])<n+2]
                for T in C(m.named,4):
                    for e_ in(1,-1):
                        rT=tuple(sorted(lab[i] for i in T))
                        really=any((X(None,[w]+[lab[i] for i in T])>0)==(e_>0) for w in out)
                        forced=not Q.solve(assumptions=ass+[e_*side(m.V,T,m.r)])
                        assert not(forced and really); st['nobody beyond: forced=%s real=%s'%(forced,not really)]+=1
        st['stars, all ring corners named=%s, k=%d'%(full,k)]+=1
for a,b in sorted(st.items()): print(a,b)
