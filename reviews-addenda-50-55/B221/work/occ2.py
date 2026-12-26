# more stars that really hold the pattern, for the patterns rarely met in occ.py
import re,sys,random,time,os
argv=sys.argv;sys.argv=['x']
import occ
from occ import *
os.chdir('/home/claude/gap1/A2/v5');sys.path.insert(0,'/home/claude/gap1/A2/v5/x220');sys.path.insert(0,'/home/claude/gap1/A2/v5');import run as A
ids=[x[4] for x in A.L];rng=random.Random(7)
low=[int(l.split()[0]) for l in open('/home/claude/gap1/B221/work/occ_all.txt') if l[0].isdigit() and int(l.split()[4])<20]
print('patterns',low,flush=True)
for i in low:
    P=PS[i];rs=[];t0=time.time()
    while len(rs)<40 and time.time()-t0<8:
        h=host(P,rng,False)
        S,want,ring,tw=h;block={frozenset(e) for e in ring};nx=1000
        for _ in range(rng.choice((0,1,2,3,4,5,6))):
            c=[(t,e) for t in S.F if t not in want for e in I.combinations(t,2) if S.adj(*e) and frozenset(e) not in block]
            if not c or len(S.ring)>=15:break
            t,e=rng.choice(c);nx+=1;S.add(t,e[0],e[1],nx)
        neg=kinds(S,want,rng)
        if neg is None or len(S.ring)<5:continue
        surf={t for t in S.F if len(neg[t])!=2 and((t in want and want[t][0]) or rng.random()<.5)};r=final(S,neg,surf,rng)
        rs.append(r)
    me=[sits(P,r) for r in rs]
    if not rs:print(i,'NO STAR',flush=True);continue
    b,_=b220(P,rs);j=ids.index(i);a=[];ok=[]
    for r in rs:
        N,Ad=A.build(r.k,r.W,[r.F['p'],r.F['q']],[{t:r.neg[f,t] for t in r.F[f]} for f in 'pq'],[r.surf['p'],r.surf['q']]);a.append(bool(A.contains(A.SS[j],N,Ad)));ok.append(all(x in A.KT for x in N))
    print(i,'stars',len(rs),'sits',sum(me),'B220 differs',sum(x!=y for x,y in zip(me,b)),'A2 only',sum(y and not x for x,y in zip(me,a)),'A2 misses',sum(x and not y for x,y in zip(me,a)),'with allowed types',sum(x and not y and o for x,y,o in zip(me,a,ok)),flush=True)
