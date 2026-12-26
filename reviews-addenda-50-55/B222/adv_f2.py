import sys,random,time,os,subprocess
from match import *
from collections import Counter
P=read('/home/claude/gap1/B222/w220/p2.pat'); seed=int(sys.argv[1]); rnd=random.Random(seed); random.seed(seed); per=int(sys.argv[2]); out=[]
def best(S,p,m):
    """decoration of S that carries the objects of p at the places m, as far as clean decorations allow"""
    d=decos(S,rnd)
    if d is None: return None
    must={fs(m[x] for x in t) for e,t in p['M']+p['H']}
    def sc(neg):
        s=0
        for f in must:
            if f in neg and len(neg[f])==2: s+=1
        for e,t,k in p['T']:
            f=fs(m[x] for x in t)
            if f in neg and k!='*':
                N=neg[f]; s+=not((k=='5' and not N)or(k=='X' and len(N)==3)or(k[0]=='1' and N=={x for x in sd(f) if m[int(k[2:])] in x}))
        return s
    ch=[]
    for r in d: z=min(map(sc,r)); ch.append(rnd.choice([x for x in r if sc(x)==z]))
    setdeco(S,*ch,rnd,.3,must); return S
for p in P:
    n=p['n']; ident={i:i for i in range(n)}; ring=[fs(s) for s in info(p)[1]]
    for z in range(per):
        W,c=list(p['W']),list(range(n)); mode=rnd.choice(['same','turn','turn','turn','deco','deco'])
        if mode=='turn' and len(W)>1:
            _,G=border(W); f=rnd.choice(list(G)); (w1,c1),(w2,c2)=cut(W,c,f); f=tuple(f); q=list(itertools.permutations(f)); rnd.shuffle(q); r=None
            for pm in q:
                if pm==f: continue
                r=glue(w1,c1,f,w2,c2,f,pm)
                if r and valid(*r): break
                r=None
            if r is None: continue
            W,c=r
            # places of the objects: near part keeps its corners, the far part its images
            m={x:x for x in c1}; t0=w2[0]
            far=dict(zip(f,pm)); 
            for a,b in zip(w2,W[len(w1):]): m2=dict(zip(a,b)); far.update(m2)
            for x in c2:
                if x not in m: m[x]=far[x]
        else: m=ident
        for _ in range(rnd.choice((0,0,1,2,3,4,6))): W,c=growat(W,c,rnd,[fs(m[x] for x in s) for s in ring] if rnd.random()<.8 else ())
        tries=0; S=Star(W,c)
        S=best(S,p,m)
        while S is None and tries<12: tries+=1; W,c=growat(W,c,rnd,[fs(m[x] for x in s) for s in ring]); S=best(Star(W,c),p,m)
        if S is None: continue
        if mode=='deco':
            r=rnd.random()
            if r<.5 and S.surf: S.surf.discard(rnd.choice(sorted(S.surf,key=str)))
            else:
                d=decos(S,rnd); s0=set(S.surf); setdeco(S,rnd.choice(d[0]),rnd.choice(d[1]),rnd,0,s0)
        # random turning, mirror, exchange of the ends
        W2,c2=rename(S.W,S.circ); ix=S.ix; k=len(c); t=rnd.randrange(k); mi=rnd.choice((1,-1)); g=lambda x:(mi*ix[x]+t)%k; sw=rnd.random()<.5
        W3=[tuple(g(x) for x in (w if not sw else (w[1],w[0],w[3],w[2]))) for w in S.W]
        R=Star(W3,list(range(k))); R.neg={fs(map(g,f)):{fs(map(g,s)) for s in v} for f,v in S.neg.items()}; R.surf={fs(map(g,f)) for f in S.surf}
        assert valid(W3,R.circ)
        out.append((p['id'],mode,R))
if __name__=='__main__':
    mine=[[q['id'] for q in P if occurs(q,R)] for _,_,R in out]
    c=Counter((mo,('own' if i in o else 'other' if o else 'none')) for (i,mo,_),o in zip(out,mine)); print('stars',len(out),'degrees',sorted(Counter(len(R.circ) for *_,R in out).items()),dict(c))
    import pickle; pickle.dump([(i,mo,R.W,R.circ,R.neg,R.surf,o) for (i,mo,R),o in zip(out,mine)],open('adv_%d.pkl'%seed,'wb')); open('adv_%d.txt'%seed,'w').write('\n'.join(txt(R) for *_,R in out)+'\n')
