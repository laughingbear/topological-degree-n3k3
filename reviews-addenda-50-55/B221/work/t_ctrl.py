# (1) my clauses against real vectors: a clause set is broken exactly if a direct computation of the facts says so. (2) random connected parts of real stars with random kinds: how often possible (control).
import sys,random
from collections import Counter
from geo import *;import sgn,t_real
rng=random.Random(5);res=Counter()
import time;t0=time.time()
for it in range(int(sys.argv[1])):
    if time.time()-t0>float(sys.argv[2]):break
    sh=t_real.shapewalk(rng.choice((9,10,11)),20,rng);V=sh.V
    Cv=[[rng.randint(-99,99) for _ in range(4)] for _ in range(V)];phi=dets(Cv,4)
    if not all(phi.values()):continue
    for (p,q) in rng.sample(sorted(sh.E),10):
        if sh.E[p,q]<5:continue
        st=sh.star(p,q);assert len(st.W)==st.k-3 and len(st.F['p'])==len(st.F['q'])==st.k-2
        W=[frozenset(t) for t in st.W];A={rng.choice(W)};n=rng.randint(1,min(4,len(W)))
        while len(A)<n:A.add(rng.choice([w for w in W if w not in A and any(len(w&a)==3 for a in A)]))
        cs=sorted(set().union(*A));cor=[st.R[c] for c in cs];named=[p,q]+cor;ix={c:i for i,c in enumerate(named)}
        own={frozenset(ix[st.R[x]] for x in e) for f in 'pq' for t in st.F[f] if any(set(t)<=a for a in A) for e in I.combinations(t,2)}
        S,C,nf,L,la=sgn.clauses(sh,named,own)
        val={}
        for T in I.combinations(sorted(named),4):val[L(T)]=phi[T]>0;val[-L(T)]=phi[T]<0
        broken=any(not any(val[x] for x in c) for c in C)
        # direct
        bad=False
        for T,o,B in sgn.facts(sh,named,own):
            if not B:bad|=phi[T]!=o
            for v in B:
                f=tuple(sorted(T+(v,)));n=0;lv=0
                for i in f:
                    R=[x for x in f if x!=i];l=-phi[tuple(R)]*sh.side(tuple(R),i);n+=l>0
                    if i==v:lv=l
                bad|=n%2==0 or(len(B)==1 and not(n==5 or(n==1 and lv<0)))
        assert broken==bad;res['clauses = direct',bad]+=1
        # the real signs satisfy the relations
        S.top+=1;assert S.S.solve(assumptions=[x for x in val if val[x]]);res['relations hold']+=1
        res['part of',len(A),'possible' if sgn.solve(S,C)[0] else 'impossible']+=1
        # parity clauses against Cramer
        un=[g for g in range(V) if g not in named]
        if un:
            g=un[0];S,C0,_,L,_=sgn.clauses(sh,named,own);S,C1,_,L,_=sgn.clauses(sh,named,own,gs=g);pts=named+[g];i2={c:i for i,c in enumerate(pts)}
            for T in I.combinations(range(V),4):
                if set(T)<=set(pts):l=S.l(*[i2[c] for c in T]);val[l]=phi[T]>0;val[-l]=phi[T]<0
            b1=[c for c in C1 if len(c)==5 and any(abs(x) not in {abs(L(T)) for T in I.combinations(sorted(named),4)} for x in c)]
            wrong=sum(not any(val[x] for x in c) for c in b1);d=0
            for T,o,B in sgn.facts(sh,named,own):
                neg=0
                for j in range(4):
                    M=[Cv[t] for t in T];M[j]=Cv[g];neg+=sg(det_int(M))!=phi[T]
                d+=(phi[T]==o)!=(neg%2==0)
            assert wrong==d;res['parity equal']+=1
for k in sorted(res,key=str):print(k,res[k])
