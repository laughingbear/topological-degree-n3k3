# for every pattern: stars that contain it (own matcher), then all regluings of one glued triangle of the part, one surface bit less, one kind changed
import sys,time,pickle
sys.argv=[sys.argv[0],sys.argv[1],'0']+sys.argv[2:]
from adv_f2 import *
per=int(sys.argv[3]); out=[]; miss=[]
def final(S,p,m,mode):
    ix=S.ix; k=len(S.circ); t=rnd.randrange(k); mi=rnd.choice((1,-1)); g=lambda x:(mi*ix[x]+t)%k; sw=rnd.random()<.5
    R=Star([tuple(g(x) for x in (w if not sw else (w[1],w[0],w[3],w[2]))) for w in S.W],list(range(k)))
    R.neg={fs(map(g,f)):{fs(map(g,s)) for s in v} for f,v in S.neg.items()}; R.surf={fs(map(g,f)) for f in S.surf}
    out.append((p['id'],mode,R,occurs(p,R)))
for p in P:
    n=p['n']; ring=[fs(s) for s in info(p)[1]]; got=0; t0=time.time(); idm={i:i for i in range(n)}
    objf={fs(t) for e,t in p['M']+p['H']}|{fs(t) for e,t,k in p['T']}
    while got<per and time.time()-t0<(8 if p["id"] not in (73,109,126) else 60):
        W,c=list(p['W']),list(range(n))
        for _ in range(rnd.choice((0,1,2,3,4,5,6,7))):
            # grow only at ring sides that are not required and do not lie on an object triangle
            W2,c2=growat(W,c,rnd,ring)
            B,_=border(W2)
            if all(f in B for f in objf): W,c=W2,c2
        S=best(Star(W,c),p,idm)
        if S is None or not occurs(p,S): continue
        got+=1; final(S,p,idm,'yes')
        # surface bit / kind
        for f in sorted(S.surf&objf,key=str)[:4]: S.surf.discard(f); final(S,p,idm,'bit'); S.surf.add(f)
        d=decos(S,rnd); s0=set(S.surf); n0=S.neg
        for _ in range(3):
            S.neg={**rnd.choice(d[0]),**rnd.choice(d[1])}; S.surf={f for f in s0 if len(S.neg[f])!=2}; final(S,p,idm,'kind')
        # regluing of each glued triangle of the part, same kinds on the triangles where still clean
        G0=[f for f in border(p['W'])[1]]
        for f in rnd.sample(G0,min(3,len(G0))):
            (w1,c1),(w2,c2)=cut(S.W,S.circ,f); f=tuple(f)
            for pm in itertools.permutations(f):
                if pm==f: continue
                r=glue(w1,c1,f,w2,c2,f,pm)
                if not r or not valid(*r): continue
                far={}; 
                for a,b in zip(w2,r[0][len(w1):]): far.update(zip(a,b))
                R=Star(*r); mm=lambda x:far.get(x,x)
                # carry the old decoration over triangle by triangle: sides of f may change fan membership, so only clean results are kept
                own1={fs(x) for t in w1 for x in comb(t,3)}
                tm=lambda t:t if t in own1 and t in R.B and t not in {fs(map(mm,x)) for x in ()} else fs(map(mm,t))
                want={}; sf=set()
                for t in S.B:
                    u=t if t in own1 else fs(map(mm,t)); g=(lambda x:x) if t in own1 else mm
                    want[u]={fs(map(g,s)) for s in n0[t]}
                    if t in s0: sf.add(u)
                assert set(want)==set(R.B)
                d2=decos(R,rnd)
                if d2 is None: continue
                ch=[min(x,key=lambda neg:sum(neg[u]!=want[u] for u in neg)) for x in d2]
                R.neg={**ch[0],**ch[1]}; R.surf={u for u in sf if len(R.neg[u])!=2}
                final(R,p,idm,'turn')
    if not got: miss.append(p['id'])
c=Counter((mo,b) for _,mo,_,b in out); print('stars',len(out),dict(c),'patterns never met',miss)
s=int(sys.argv[1]); pickle.dump([(i,mo,R.W,R.circ,R.neg,R.surf,b) for i,mo,R,b in out],open(f'adv2_f2_{s}.pkl','wb')); open(f'adv2_f2_{s}.txt','w').write('\n'.join(txt(R) for *_,R,b in out)+'\n')
