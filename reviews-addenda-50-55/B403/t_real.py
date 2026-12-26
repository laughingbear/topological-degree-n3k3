import random,sys,itertools,time
from shapes import *
import price
rng=random.Random(int(sys.argv[1]));TL=float(sys.argv[2]);t0=time.time()
st=dict(shapes=0,stars=0,occ=0,clauses=0,Eclauses=0,learn=0,bad=0,tree=0,damm=0,maxn=0)
kinds={}
def bad(*a): st['bad']+=1;print('BAD',*a,flush=True)
while time.time()-t0<TL:
    V=rng.choice([7,8,9,10,11]);X=grow(V,rng);nz=rng.choice([500,3000,8000,15000])
    c=[sum(v[i] for v in X)//V for i in range(4)]
    W=[tuple(x-a+rng.randint(-nz,nz) for x,a in zip(v,c)) for v in X]
    try:s=Shape(X,W)
    except ValueError: continue
    st['shapes']+=1
    for p,q in itertools.permutations(range(V),2):
        r=ring(s,p,q);k=len(r)
        if k<5: continue
        st['stars']+=1
        Wt=[T for T in C(sorted(r),4) if set((p,q)) in map(set,s.B[T])]
        if len(Wt)!=k-3: bad('tree size')
        pos={x:i for i,x in enumerate(r)}
        for a,b,c_ in C(range(k),3):
            if s.g(p,q,r[a],r[b],r[c_])<0: bad('G3')
        def exactly(T,B):
            T=tuple(sorted(T)); return frozenset(B) in s.B[T]
        tt=[tuple(sorted(T,key=pos.get)) if s.g(q,*sorted(T,key=pos.get))>0 else (lambda t:(t[1],t[2],t[3],t[0]))(sorted(T,key=pos.get)) for T in Wt]
        faces={}
        for i,(a,b,c_,d) in enumerate(tt):
            for f,kk in(((a,b,c_),'q'),((a,c_,d),'q'),((a,b,d),'p'),((b,c_,d),'p')): faces.setdefault(frozenset(f),[]).append((i,kk))
        brd={}
        for f,v in faces.items():
            if len(v)==2:
                if v[0][1]==v[1][1]: bad('glue kinds')
            else:
                kk=v[0][1]; own,oth=(p,q) if kk=='p' else(q,p)
                if not exactly((oth,)+tuple(f),{own}): bad('fan kind')
                t=tuple(sorted(f,key=pos.get));S=(own,oth)+t;l=[s.lam(S,i) for i in range(5)]
                su=tuple(sorted((own,)+t)) in s.surfset
                inn=[tuple(sorted((p,q)+tuple(x for x in t if x!=y))) not in s.surfset for y in t]
                if min(l)>0: kd='5'
                elif l.count(1)==1 and l[1]>0 and all(inn): kd='X'
                elif l.count(1)==1 and l[0]<0 and not su and all(inn[j] for j in range(3) if l[j+2]<0): kd='1:%d'%[j for j in range(3) if l[j+2]>0][0]
                else: kd=None
                brd[f]=(kk,t,kd,su,v[0][0],sum(inn))
        if len(brd)!=2*(k-2): bad('border')
        adj={i:set() for i in range(len(tt))}
        for v in faces.values():
            if len(v)==2: adj[v[0][0]].add(v[1][0]);adj[v[1][0]].add(v[0][0])
        clean=set(i for i in range(len(tt)) if all(v[2] for v in brd.values() if v[4]==i)); okT=list(range(len(tt)))
        # connected subsets of okT up to size 6
        subs=set(frozenset([i]) for i in okT);allS=set(subs)
        for _ in range(5):
            subs={u|{y} for u in subs for x in u for y in adj[x] if y in okT and y not in u};allS|=subs
        allS=list(allS);rng.shuffle(allS);allS.sort(key=lambda O:-sum(1 for v in brd.values() if v[4] in O and v[2])/len(O)-len(O)*.4)
        for O in allS[:3]:
            cs=sorted({x for i in O for x in tt[i]},key=pos.get);n=len(cs);ix={x:i for i,x in enumerate(cs)}
            tri=[]
            for f,(kk,t,kd,su,i,ni) in brd.items():
                if i in O and kd and rng.random()<.8:
                    t2=tuple(ix[x] for x in t);kd2=kd if not kd.startswith('1:') else '1:%d'%t2[int(kd[2:])]
                    if rng.random()<.5: kd2='*'
                    tri.append((kk,t2,kd2,su))
            rs=set()
            for i in range(n):
                a,b=cs[i],cs[(i+1)%n]
                if tuple(sorted((p,q,a,b))) in s.surfset and rng.random()<.5: rs.add(frozenset((ix[a],ix[b])))
            P=dict(id=0,n=n,rho=3,T=[tuple(ix[x] for x in tt[i]) for i in O],tri=tri,ring=rs)
            pt=price.Pat(P);mp=[p,q]+cs;st['occ']+=1;st['maxn']=max(st['maxn'],n)
            val={}
            def fill(e):
                for key,v in pt.V.d.items():
                    if key[0]=='l':continue
                    if pt.e in key[1]:
                        if e is None: continue
                    m=[mp[x] if x!=pt.e else e for x in key[1]]
                    val[v]=(s.g(*m) if key[0]=='g' else s.chi(*m))>0
                for key,v in pt.V.d.items():
                    if key[0]=='l':
                        S=tuple(mp[x] for x in key[1]);val[v]=s.lam(S,key[1].index(key[2]))>0
            fill(None)
            sat=lambda cl:all(any(val[abs(x)]==(x>0) for x in c) for c in cl)
            for nm,cl in(('hard',pt.hard),('g',pt.gcl),('v',pt.vv),('chi',pt.chicl),('pend',getattr(pt,'pend',[]))):
                st['clauses']+=len(cl)
                if not sat(cl): bad(nm,P)
            for e in range(V):
                if e in mp: continue
                fill(e);st['Eclauses']+=len(pt.hardE)+len(pt.gclE)
                if not sat(pt.hardE) or not sat(pt.gclE): bad('E',P)
            # run the solver: learned facts must be true facts of the real shape whenever their premise holds
            if n<=7 or rng.random()<.2:
                r,_=pt.run();kinds[r]=kinds.get(r,0)+1
                for i,K,gl in pt.learned:
                    kind,T,B=pt.cand[i]
                    def lit(x):
                        key=[a for a,b in inv[abs(x)]][0] if 0 else inv[abs(x)]
                        return ((s.g(*[mp[y] for y in key[1]])>0)==(x>0))
                    inv={v:key for key,v in pt.V.d.items()}
                    if all(lit(x) for x in K):
                        named_ok= all((s.g(*[mp[y] for y in T],mp[x])==s.g(*[mp[y] for y in T],mp[pt.named[[z for z in range(len(mp)) if z not in T][0]]])) == ((x in B)==([z for z in range(len(mp)) if z not in T][0] in B)) for x in range(len(mp)) if x not in T)
                        if named_ok:
                            st['learn']+=1
                            if not exactly([mp[y] for y in T],[mp[y] for y in B]): bad('learned fact false',kind,T,B)
                # direct damage in O
                dam=0;ring_=cs
                for R in C(ring_,3):
                    for a,o in((p,q),(q,p)):
                        if tuple(sorted((a,)+R)) in s.surfset and s.facesign(tuple(sorted((a,)+R)))<0: dam+=3
                        for c_ in ring_:
                            if c_ not in R and exactly((a,)+R,{c_}):
                                S=(c_,a)+R;l=[s.lam(S,i) for i in range(5)]
                                if not(min(l)>0 or(l.count(1)==1 and l[0]<0)): dam+=1
                for T in C(ring_,4):
                    if exactly(T,{p,q}):
                        for x in(p,q):
                            if [s.lam((x,)+T,i) for i in range(5)].count(1)%2==0: dam+=3
                    for c_ in ring_:
                        if c_ not in T and exactly(T,{p,q,c_}) and [s.lam((c_,)+T,i) for i in range(5)].count(1)%2==0: dam+=1
                allc=set(O)<=clean; st['allclean']=st.get('allclean',0)+allc
                if r=='UNSAT' and dam<3 and allc: bad('UNSAT but damage',dam)
                st['damm']+=dam>=3
print(st,kinds)
