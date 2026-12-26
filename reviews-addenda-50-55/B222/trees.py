# own enumerator of the pair of fans + ball W: grow by one corner at a ring side
def grow(st):
    k,Fp,Fq,W=st
    out=[]
    for i in range(k):                       # new corner between i and i+1
        sh=lambda x:x if x<=i else x+1
        b,a,d=i,i+1,(i+1)%k
        d=sh(d)
        P={tuple(sorted(map(sh,t))) for t in Fp};Q={tuple(sorted(map(sh,t))) for t in Fq};w={tuple(sorted(map(sh,t))) for t in W}
        for sw in (0,1):
            A,B=(P,Q) if not sw else (Q,P)
            t=[t for t in B if b in t and d in t]; assert len(t)==1; t=t[0]; c=[x for x in t if x not in(b,d)][0]
            A2=A|{tuple(sorted((b,a,d)))}; B2=(B-{t})|{tuple(sorted((a,b,c))),tuple(sorted((a,c,d)))}
            X=(A2,B2) if not sw else (B2,A2)
            out.append((k+1,frozenset(X[0]),frozenset(X[1]),frozenset(w|{tuple(sorted((a,b,c,d)))})))
    return out
def maps(k):
    for m in (1,-1):
        for r in range(k): yield [(m*x+r)%k for x in range(k)]
def img(st,f,sw):
    k,P,Q,W=st; g=lambda S:frozenset(tuple(sorted(f[x] for x in t)) for t in S)
    P,Q,W=g(P),g(Q),g(W); return (k,Q,P,W) if sw else (k,P,Q,W)
def key(st): return (sorted(st[1]),sorted(st[2]),sorted(st[3]))
def canon(st):
    return min((img(st,f,s) for f in maps(st[0]) for s in(0,1)),key=key)
def level(K):
    # k=3: both fans the same triangle, no tetrahedron
    cur={(3,frozenset({(0,1,2)}),frozenset({(0,1,2)}),frozenset())}
    for k in range(4,K+1):
        cur={canon(y) for x in cur for y in grow(x)}
        yield k,cur
WT=dict(mark=0,u=636,a1=0,a2=524,M=376,Xb=-400,h=148,b2=284,bs=-28,bi=454)
def decor(k,F):
    """all clean decorations of one fan: list of (weight, tokens) tokens=(t,kind,bit)"""
    F=sorted(F); side={}
    for t in F:
        for a,b in ((0,1),(1,2),(0,2)): side.setdefault((t[a],t[b]),[]).append(t)
    inner=[e for e,v in side.items() if len(v)==2]
    import itertools
    res=[]
    for ch in itertools.product((0,1),repeat=len(inner)):
        neg={t:[] for t in F}
        for e,c in zip(inner,ch): neg[side[e][c]].append(e)
        if any(len(v)==1 for v in neg.values()): continue
        opts=[]
        for t in F:
            n=len(neg[t]); j=sum(len(side[e])==2 for e in ((t[0],t[1]),(t[1],t[2]),(t[0],t[2])))
            if n==0: opts.append([(t,'5',b,('mark' if b else 'u',)[0] if j==1 else ('a1' if b else 'a2') if j==2 else ('bs' if b else 'bi')) for b in(0,1)])
            elif n==3: opts.append([(t,'X',b,'Xb' if b else 'h') for b in (0,1)])
            else:
                x=(set(neg[t][0])&set(neg[t][1])).pop(); opts.append([(t,x,0,'M' if j==2 else 'b2')])
        for o in itertools.product(*opts): res.append((sum(WT[z[3]] for z in o),o))
    return res
if __name__=='__main__':
    import time
    t0=time.time()
    for k,S in level(9):
        if k<5: continue
        tot=bad=0
        import numpy as np; mn=10**9
        for st in S:
            a=np.sort([w for w,_ in decor(k,st[1])] or [10**6]); b=np.sort([w for w,_ in decor(k,st[2])] or [10**6])
            tot+=len(a)*len(b); bad+=int(np.searchsorted(b,2024-a,side='left').sum()); mn=min(mn,a[0]+b[0]-2000)
        print(k,'balls up to symmetry',len(S),'clean decorated',tot,'with F<3/25',bad,'least F*200',mn,'%.0fs'%(time.time()-t0),flush=True)
