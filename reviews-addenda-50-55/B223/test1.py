from real import *
rng=random.Random(5)
stats=Counter()
def coeffs(D,T,z):  # signs of the coefficients of C_z in the basis T, by Cramer
    r=[]
    for i in range(4):
        L=list(T); L[i]=z
        p=sorted(L); inv=sum(1 for a in range(4) for b in range(a+1,4) if L[a]>L[b])
        r.append((-1)**inv*D[tuple(p)]*D[T])
    return r
def A(S,sgn,cs,odd): pass
def surface(sd,rem=frozenset()):  # tetrahedra of the hull without rem: T -> beyond side
    out={}
    for T,(a,b) in sd.items():
        if rem&set(T): continue
        if a<=rem: out[T]=a
        elif b<=rem: out[T]=b
    return out
shapes=[]
for n in (7,8,9,10): shapes+= [cyc(n,rng)]
while len(shapes)<16:
    P=grow(rng.choice([8,8,9,9,10]),rng,1500)
    if P: shapes.append(P)
print("shapes",[len(p) for p in shapes],flush=True)
for P in shapes:
    n=len(P); chi=chi_of(P); assert neighbourly(chi,n)
    sd=sides(chi,n); K=surface(sd)
    degs=Counter(e for T in K for e in C(T,2)); assert len(degs)==n*(n-1)//2
    inv=tuple(sorted(Counter(degs.values()).items())); stats['shape',n,inv]+=1
    # number of T by size of the smaller side
    lev=Counter()
    for T,(a,b) in sd.items():
        lev[len(a)]+=1; lev[len(b)]+=1
    for L in range(0,(n-5)//2+1): stats['level',n,L,lev[L]]+=1
    link={}
    for e in degs:
        adj=defaultdict(set)
        for T in K:
            if set(e)<=set(T):
                x,y=[c for c in T if c not in e]; adj[x].add(y); adj[y].add(x)
        o=[min(adj)]; prev=None
        while True:
            nx=[y for y in adj[o[-1]] if y!=prev]; prev=o[-1]
            if nx[0]==o[0] and len(o)>2: break
            if nx[0] in o: nx=nx[1:]
            if not nx or nx[0]==o[0]: break
            o.append(nx[0])
        assert len(o)==len(adj)==degs[e]; link[e]=o
    def beyond(T): 
        a,b=sd[T]; return [a,b]
    def fan(p,q): # triangles t with p+t having exactly q beyond
        return {tuple(c for c in T if c!=p) for T,(a,b) in sd.items() if p in T and q not in T and frozenset([q]) in (a,b)}
    for (p,q),c in link.items():
        k=len(c); fp,fq=fan(p,q),fan(q,p)
        assert len(fp)==len(fq)==k-2 and all(set(t)<=set(c) for t in fp|fq); stats['fan size k-2, corners in link']+=2
        if k>=4: assert not fp&fq; stats['fans share no triangle, k>=4']+=1
        sub=set(c)|{p,q}
        # conclusion from named corners only
        for a,b,f in((p,q,fp),(q,p,fq)):
            loc={t for t in C(sorted(c),3) if any(x&sub=={b} for x in sd[tuple(sorted(t+(a,)))])}
            assert loc==f; stats['fan decided by link corners']+=1
        ball={T for T,(a,b) in sd.items() if frozenset((p,q)) in (a,b)}
        extra=[T for T in ball if not set(T)<=set(c)]
        if extra: stats['ball with corner off the link']+=1; continue
        loc={T for T in C(sorted(c),4) if any(x&sub=={p,q} for x in sd[T])}
        if k>=5: assert loc==ball; stats['ball decided by link corners']+=1; stats['ball size-(k-3)',len(ball)-(k-3)]+=1
        else: stats['k<=4 ball equal',loc==ball]+=1
        bd=Counter(t for T in ball for t in C(T,3)); assert {t for t in bd if bd[t]%2}==fp^fq
        for i in range(k):
            x,y=c[i-1],c[(i+1)%k]; cc=c[i]; t=tuple(sorted((x,cc,y)))
            for a,b,fa,fb in((p,q,fp,fq),(q,p,fq,fp)):
                deg3=degs[tuple(sorted((a,cc)))]==3
                if k>=4:
                    if deg3:
                        assert t in fb and t not in fa and tuple(sorted((x,y))) not in {e for u in fa for e in C(u,2)}
                        stats['degree-3 edge a-c: ear at b, not at a']+=1
                    if t in fb: assert deg3==(tuple(sorted(t+(a,))) in K); stats['ear; hidden face in surface iff degree 3',deg3]+=1
                if deg3:
                    S=tuple(sorted({a,cc,b,x,y}))
                    for w in range(n):
                        if w in S: continue
                        S6=tuple(sorted(S+(w,))); m=dict(zip(S6,split6(chi,S6)))
                        assert {z for z in S6 if m[z]==m[w]}=={w,a,cc}; stats['degree-3: other corner splits w,a,c']+=1
    for rep in range(6):
        W=[[rng.randint(-50,50) for _ in range(4)] for _ in range(n)]; D=D_of(W)
        if 0 in D.values(): continue
        def sgnT(T,B): # sign of T on the hull without B
            w=next(w for w in range(n) if w not in T and w not in B); return lam(chi,D,tuple(sorted(T+(w,))))[w]
        us=[rng.sample(range(-60,61),4) for _ in range(3)]; res=set()
        def tot(rem,u):
            D2=D_of(W+[u]); 
            if 0 in D2.values(): return None
            K0=surface(sd,rem); s=[0]*5; q=0
            for T,B in K0.items():
                g=sgnT(T,rem); neg=sum(1 for c in coeffs(D2,T,n) if c<0); s[neg]+=g; q+=g<0
            return s,q
        vals=[tot(frozenset(),u) for u in us]; vals=[v for v in vals if v]
        assert len({(tuple(v[0][i] for i in(0,1,3,4)),v[1]) for v in vals})==1
        s,q=vals[0]; d=s[0]; A1=s[1]; assert s[4]==d and s[3]==A1; DD=Fr(q,2)+A1; assert DD>=0
        npairs=ev=0; sw=0; dA=0; I=0; Hsum=0; Dm=[]
        for v in range(n):
            Kv=surface(sd,frozenset([v])); N=[T for T,B in Kv.items() if B]
            for T in N:
                l=lam(chi,D,tuple(sorted(T+(v,)))); pos=sum(x>0 for x in l.values()); a=pos-(l[v]>0)
                assert (sgnT(T,{v})<0)==(l[v]>0)
                ev+=pos%2==0; npairs+=1; sw+=(a==4)-(a==0); dA+=(pos>=4)-(pos<=1)
                # number of negative coefficients of C_v
                assert sum(c<0 for c in coeffs(D,T,v))==sum(l[j]==l[v] for j in T)
            sv,qv=tot(frozenset([v]),us[0]) or (None,None)
            if sv is None: Dm=None; break
            Dm.append(Fr(qv,2)+sv[1])
            dA0=A1-sv[1]; dA-=dA0
        if Dm is None: continue
        assert dA==0 and sw==4*d+A1 and npairs==n*(n-4)
        assert DD-sum(Dm)/n==Fr(ev+n,2*n); stats['T1 T2 T3 T4, Theorem D exact']+=1
        # product rule form
        for S in C(range(n),5):
            l=lam(chi,D,S); pr=chi[S]
            for i in range(5): pr*=D[S[:i]+S[i+1:]]
            assert (pr>0)==(sum(x>0 for x in l.values())%2==1)
        stats['product form']+=1
        # parity versus product rule for every T, B, z
        for T,(a,b) in sd.items():
            for B in(a,b):
                rest=[w for w in range(n) if w not in T and w not in B]
                if not rest: continue
                g=sgnT(T,B)
                for z in range(n):
                    if z in T: continue
                    par=(sum(c<0 for c in coeffs(D,T,z))%2==0)==(g>0)
                    l=lam(chi,D,tuple(sorted(T+(z,)))); odd=sum(x>0 for x in l.values())%2==1
                    assert par==(odd if z not in B else not odd)
                    if z in B: assert l[z]==-g
                    else: assert l[z]==g
        stats['parity = product rule inside, opposite beyond']+=1
for k,v in sorted(stats.items(),key=str): print(k,v)
