from sph import *
def ties(K,k=8):
    deg=defaultdict(int);V=set()
    for t in K:
        V|=set(t)
        for f in itertools.combinations(t,2): deg[f]+=1
    hi=0;pess=0
    for v in V:
        L=sorted(((d,(set(e)-{v}).pop()) for e,d in deg.items() if v in e),key=lambda x:-x[0])
        T=[t for t in K if v in t]
        if len(L)<=k: continue
        c=L[k-1][0];B={b for d,b in L if d>c};tie=[b for d,b in L if d==c]
        while len(B)<k:
            un=[t for t in T if not B&(set(t)-{v})]
            b=min(tie,key=lambda b:sum(b in t for t in un));tie.remove(b);B.add(b)
        hi+=sum(1 for t in T if not B&set(t))
    return hi/len(V)**2
def comps(items,adj):
    items=set(items);n=0
    while items:
        n+=1;st=[items.pop()]
        while st:
            x=st.pop()
            for y in list(items):
                if adj(x,y): items.discard(y);st.append(y)
    return n
def more(K):
    deg=defaultdict(int);V=set();tr=set()
    for t in K:
        V|=set(t)
        for f in itertools.combinations(t,2): deg[f]+=1
        for f in itertools.combinations(t,3): tr.add(f)
    st8=sum(max(deg[e] for e in itertools.combinations(t,2))>=8 for t in tr)/len(tr)
    star={v:[t for t in K if v in t] for v in V}
    lv={v:{x for t in star[v] for x in t} for v in V}
    le={v:{e for t in star[v] for e in itertools.combinations(t,2)} for v in V}
    lt={v:{e for t in star[v] for e in itertools.combinations(t,3)} for v in V}
    r=dict(a=0,b=0,c=0,d=0);nedge=0;P=0
    for a,b in itertools.combinations(sorted(V,key=str),2):
        P+=1;cv=lv[a]&lv[b]-{a,b};E=le[a]&le[b]
        # common link vertices/edges not using a,b
        E=[e for e in E if a not in e and b not in e];cv=cv-{a,b}
        par={x:x for x in cv}
        def fd(x):
            while par[x]!=x:x=par[x]
            return x
        for x,y in E:
            par[fd(x)]=fd(y)
        n=len({fd(x) for x in cv})
        ed=b in lv[a]; nedge+=ed
        T=[t for t in lt[a]&lt[b] if a not in t and b not in t]
        nt=comps(T,lambda x,y:len(set(x)&set(y))==2) if T else 0
        if n>=2: r['a']+=1; r['b']+=not ed
        if nt>=2: r['c']+=1
    return dict(ties_hi=ties(K),stay=st8,broken_all=r['a']/P,broken_nonedge=r['b']/max(1,P-nedge),nonedges=P-nedge,triangles_broken=r['c']/P)
for n,K in [('P822 m=%d'%m,p822(m)) for m in(4,6,8,16,30,46)]+[('cyc40',cyclic(40)),('cyc12',cyclic(12)),('poly20',polys(20,20))]+[('sewn%d s%d'%(n,s),sewn(n,s)) for n,s in((40,1),(40,2),(140,2))]:
    x=more(K);print(n,' '.join(f'{k}={v:.3f}' for k,v in x.items()),flush=True)
