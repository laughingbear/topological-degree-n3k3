import re,ast,sys
P='/home/claude/lean707/proj/Priced/'
pats=[];cur=None
for ln in open('/home/claude/lean707/B364/F1.pat'):
    w=ln.split()
    if not w: continue
    if w[0]=='pattern': cur=dict(id=int(w[1]),lines=[]);pats.append(cur)
    elif w[0]=='nodes': cur['n']=int(w[1]);cur['nodes']=[tuple(map(int,x.split(','))) for x in w[2:]]
    elif w[0]=='rho': cur['rho']=int(w[1])
    elif w[0]=='mode': pass
    else: cur['lines'].append(w)
print('file ids', len(pats), len(set(p['id'] for p in pats)))
def conv(p):
    tris={};surf=set();ring=set();cnt={}
    def add(s,t,k):
        key=(s=='p',tuple(sorted(t)))
        if k is None: tris.setdefault(key,None)
        else:
            assert tris.get(key) in (None,k),(p['id'],key); tris[key]=k
    for w in p['lines']:
        if w[0]=='S': ring.add(tuple(sorted(map(int,w[1:3]))));continue
        s=w[1];t=tuple(map(int,w[2:5]));srt=sorted(t)
        if w[0]=='T':
            k=w[5]
            if k=='*': k=None
            elif k=='5': k=(True,)*5
            elif k=='X': k=(s=='q',s=='p',False,False,False)
            else:
                c=int(k.split(':')[1]);assert c in t; k=(False,False)+tuple(x==c for x in srt)
            add(s,t,k)
        elif w[0] in 'HM':
            add(s,t,None);surf.add((s=='p',tuple(srt)))
            if w[0]=='M':
                for x in t[1:]: ring.add(tuple(sorted((t[0],x))))
        else: raise Exception(w)
    side={True:set(),False:set()}
    for (s,t) in tris:
        for i in range(3):
            side[s].add(tuple(x for j,x in enumerate(t) if j!=i))
    ring|=side[True]&side[False]
    return p['n'],{tuple(sorted(x)) for x in p['nodes']},tris,surf,ring
src=open(P+'PriceAll.lean').read()
blk=src[src.index('def pats149'):];blk=blk[:blk.index(']')]
lst=[(int(a),int(b)) for a,b in re.findall(r'\(Q(\d+)_o, (\d)\)',blk)]
print('list len',len(lst),'order ok',[a for a,_ in lst]==list(range(149)))
print('price mismatch',[a for a,b in lst if pats[a]['rho']!=b])
from collections import Counter;print('prices',Counter(b for _,b in lst))
bad=0
for i in range(149):
    s=open(P+f'Pr{i}.lean').read()
    m=re.findall(rf'def Q{i}_o : Obj := ⟨(.*)⟩',s);assert len(m)==1
    e=m[0].replace('true','True').replace('false','False').replace('none','None')
    e=re.sub(r'some (\[[^\]]*\])',r'\1',e)
    n,tets,tris,surf,ring,sides=ast.literal_eval('('+e+')')
    T={}
    for b,t,k in tris:
        assert t==sorted(t) and (b,tuple(t)) not in T; T[(b,tuple(t))]=None if k is None else tuple(k)
    L=(n,{tuple(t) for t in tets},T,{(b,tuple(t)) for b,t in surf},{tuple(r) for r in ring})
    assert all(t==sorted(t) for t in tets) and sides==[] and len(tets)==len(L[1])
    F=conv(pats[i])
    if L!=F:
        bad+=1;print('DIFF',i)
        for name,a,b in zip(['n','tets','tris','surf','ring'],L,F):
            if a!=b: print('  ',name,'lean',a,'file',b)
    # diagonals: nodes a,b,c,d, ac q side, bd p side; circular order; glueing
    q={};
    for a,b,c,d in pats[i]['nodes']:
        S=tuple(sorted((a,b,c,d)));k=S.index(a)
        cyc=S[k:]+S[:k]
        if (a,b,c,d)!=cyc: print('order',i,(a,b,c,d))
        q[S]=({frozenset((a,b,c)),frozenset((c,d,a))},{frozenset((d,a,b)),frozenset((b,c,d))})
    if not F[2]: print('no triangle',i)
    for (s,t) in F[2]:
        own=[S for S in q if set(t)<=set(S)]
        if len(own)!=1 or frozenset(t) not in q[own[0]][1 if s else 0]: print('face type',i,s,t,own)
    adj={S:set() for S in q}
    for S in q:
        for R in q:
            f=frozenset(S)&frozenset(R)
            if S!=R and len(f)==3:
                adj[S].add(R)
                if (f in q[S][0])==(f in q[R][0]): print('glue type',i,S,R)
    seen={next(iter(q))};st=list(seen)
    while st:
        for R in adj[st.pop()]:
            if R not in seen: seen.add(R);st.append(R)
    if len(seen)!=len(q): print('not connected',i)
    if n!=len(q)+3: print('n',i)
print('differences',bad)
