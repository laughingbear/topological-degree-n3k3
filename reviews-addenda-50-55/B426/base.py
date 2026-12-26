from itertools import combinations
def faces(ts):
    S=set()
    for t in ts:
        t=tuple(sorted(t))
        for r in range(1,len(t)+1): S.update(combinations(t,r))
    return S
def ind(S,W): W=set(W); return {s for s in S if all(x in W for x in s)}
def chi(S): return sum((-1)**(len(s)-1) for s in S)
def link(S,v): return {tuple(x for x in s if x!=v) for s in S if v in s and len(s)>1}
def betti2(S):
    by={}
    for s in S: by.setdefault(len(s)-1,[]).append(s)
    rk={0:0}; d=max(by) if by else -1
    for k in range(1,d+1):
        ix={s:i for i,s in enumerate(by[k-1])}; piv={}; r=0
        for s in by[k]:
            v=0
            for f in combinations(s,k): v^=1<<ix[f]
            while v:
                h=v.bit_length()
                if h in piv: v^=piv[h]
                else: piv[h]=v; r+=1; break
        rk[k]=r
    return tuple(len(by[k])-rk[k]-rk.get(k+1,0) for k in range(d+1))
stat={'collapse':0,'hom':0}
def contr(S):
    """greedy collapse to a point = contractible; else mod 2 homology"""
    if not S: return False
    if chi(S)!=1: return False
    co={s:set() for s in S}
    for s in S:
        for f in combinations(s,len(s)-1):
            if f: co[f].add(s)
    A=set(S); st=[s for s in A if len(co[s])==1]
    while st:
        s=st.pop()
        if s not in A or len(co[s])!=1: continue
        t=next(iter(co[s]))
        if co[t]: continue
        A-= {s,t}
        for u in (t,s):
            for f in combinations(u,len(u)-1):
                if f in A:
                    co[f].discard(u)
                    if len(co[f])==1: st.append(f)
                    # f may have become free facet: its faces can be tried
                    if not co[f]:
                        for g in combinations(f,len(f)-1):
                            if g in A and len(co[g])==1: st.append(g)
    if len(A)==1: stat['collapse']+=1; return True
    stat['hom']+=1
    b=betti2(S); return b[0]==1 and not any(b[1:])
def Kst(m):
    N=2*m+1
    a=lambda i:('a',i); b=lambda i:('b',i); c=lambda i:('c',i); o=('o',0)
    def bd(ts):
        cnt={}
        for t in ts:
            for f in combinations(sorted(t),3): cnt[f]=cnt.get(f,0)+1
        assert max(cnt.values())<=2
        return [f for f in cnt if cnt[f]==1]
    sq={(i,j):(a(i),a(i+1),b(j),b(j+1)) for i in range(1,2*m+1) for j in range(1,2*m+1)}
    B=[[ij for ij in sq if 4*k<=sum(ij)<=4*k+3] for k in range(m+1)]
    T0=[f+(o,) for f in bd(sq.values())]
    for k in range(m+1): T0+=[f+(c(k),) for f in bd([sq[x] for x in B[k]])]
    T0={tuple(sorted(t)) for t in T0}; T1=set(T0); tk=[]
    for k in range(m):
        t=(a(1),a(2),b(4*k+3)) if 4*k+4<=2*m else (a(4*k+4-2*m),b(2*m),b(N))
        tk.append(tuple(sorted(t)))
        for x in (k,k+1):
            T1.remove(tuple(sorted(t+(c(x),))))
        for e in combinations(t,2): T1.add(tuple(sorted(e+(c(k),c(k+1)))))
    X=[a(i) for i in range(1,N+1)]+[b(i) for i in range(1,N+1)]+[c(k) for k in range(m+1)]+[o]
    mem=[tuple(sorted((a(i),b(j),c((i+j)//4)))) for i in range(1,2*m+1) for j in range(1,2*m+1) if (i+j)%4==0]
    return N,X,T0,T1,tk,mem,sq,B
def is_circle(E):
    E=[e for e in E if len(e)==2]; adj={}
    for x,y in E: adj.setdefault(x,[]).append(y); adj.setdefault(y,[]).append(x)
    if not adj or any(len(v)!=2 for v in adj.values()): return False
    s=next(iter(adj)); seen={s}; st=[s]
    while st:
        for y in adj[st.pop()]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==len(adj)
def is_sphere2(S):
    vs=[s[0] for s in S if len(s)==1]
    return bool(vs) and betti2(S)==(1,0,1) and all(is_circle(link(S,v)) for v in vs)
