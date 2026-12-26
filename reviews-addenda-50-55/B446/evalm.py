# direct evaluator: takes explicit orders + signs, tests the rules word by word; no use of the clause generator
import itertools as I, json, sys
from rules import Enc, grid
from pysat.solvers import Solver
def extract(e,mod):
    m=set(x for x in mod if x>0); val=lambda l: l if isinstance(l,bool) else ((l in m) if l>0 else (-l not in m))
    place={p:sum(val(e.lt(q,p)) for q in e.P if q!=p) for p in e.P}
    time={h:sum(val(e.tl(g,h)) for g in e.H if g!=h) for h in e.H}
    sg={h:{frozenset(t):val(e.v[('s',h)+tuple(sorted(t))]) for t in I.combinations(e.P,3)} for h in e.H}
    return place,time,sg
def check(M,place,time,sg,rules='12345JK'):
    bad=[]; P=list(place); H=sorted(time,key=time.get)
    assert sorted(place.values())==sorted(set(place.values())) and all(place[p]<place[q] for p in P for q in P if p[0]=='b' and q[0]=='c')
    ch=lambda s:sum(x!=y for x,y in zip(s,s[1:]))
    S=sorted(P,key=place.get)
    for h in H:
        for a,b,c,d in I.combinations(S,4):
            if ch([sg[h][frozenset(t)] for t in ((a,b,c),(a,b,d),(a,c,d),(b,c,d))])>1: bad.append(('S1',h,a,b,c,d))
    for t in I.combinations(S,3):
        if ch([sg[h][frozenset(t)] for h in H])>1: bad.append(('S2',t))
    def below(p,q,r,h):
        o=sorted((p,q,r),key=place.get); s=sg[h][frozenset(o)]
        return s if o[1]==p else not s
    ab=lambda *a: not below(*a)
    side=lambda p:abs(place[p]-nb+.5)
    nb=sum(p[0]=='b' for p in P)
    b=lambda T:('b',T[0]); c=lambda T:('c',T[1])
    def left(T,U,h):
        return ab(b(U),b(T),c(T),h) if place[b(U)]>place[b(T)] else below(b(T),b(U),c(U),h)
    def right(T,U,h):
        return ab(c(U),b(T),c(T),h) if place[c(U)]<place[c(T)] else below(c(T),b(U),c(U),h)
    for T,U in I.permutations(M,2):
        t,u=T[2],U[2]
        if t==u:
            if left(T,U,t)!=right(T,U,t): bad.append(('S3',T,U))
        elif time[t]<time[u]:
            if T[0]==U[0]: ok=any(below(c(T),b(T),c(U),x) for x in (t,u)); r='S4'
            elif T[1]==U[1]: ok=any(below(b(T),b(U),c(T),x) for x in (t,u)); r='S4'
            else: ok=any(left(T,U,x) for x in (t,u)) and any(right(T,U,x) for x in (t,u)); r='S5'
            if not ok: bad.append((r,T,U))
    for flip in (0,1):
        bl=ab if flip else below
        for T1,T2 in I.permutations(M,2):
            t=T1[2]
            if T2[2]!=t: continue
            if not (left(T1,T2,t) if flip else left(T2,T1,t)): continue
            for T3 in M:
                t3=T3[2]
                if not (time[t3]>time[t] if flip else time[t3]<time[t]): continue
                for f,g in ((b,c),(c,b)):   # plain, mirror
                    x,z,x2,z2,x3,z3=f(T1),g(T1),f(T2),g(T2),f(T3),g(T3)
                    if z3==z and side(z)<side(z2) and bl(x,x2,z,t) and bl(z2,x,z,t3) and bl(z2,x,z,t): bad.append(('K',flip,T1,T2,T3))
                    if x3==x and z3!=z2 and side(x)<side(x2) and bl(x,x2,z3,t) and bl(z2,x,z3,t3) and bl(z2,x,z3,t): bad.append(('J',flip,T1,T2,T3))
    return bad
if __name__=='__main__':
    for p,m in ((3,3),(3,5),(4,4)):
        e=Enc(*grid(p,m))
        with Solver(name='cadical153',bootstrap_with=e.cl) as S:
            print(p,m,S.solve()); pl,ti,sg=extract(e,S.get_model())
        print(' violations',check(e.M,pl,ti,sg))
        print(' b order out->in',[q[1] for q in sorted(pl,key=pl.get) if q[0]=='b'],'c order in->out',[q[1] for q in sorted(pl,key=pl.get) if q[0]=='c'],'times',sorted(ti,key=ti.get))
        json.dump({'members':e.M,'place':[[*k,v] for k,v in pl.items()],'time':ti,'signs':[[h,sorted(t),v] for h in sg for t,v in sg[h].items()]},open(f'model-{p}x{m}.json','w'))
        import random
        # sensitivity: flip one sign at random, how often is a violation seen
        n=0
        for _ in range(100):
            h=random.choice(list(sg)); t=random.choice(list(sg[h])); sg[h][t]^=True; n+=bool(check(e.M,pl,ti,sg)); sg[h][t]^=True
        print(' single sign flips seen as violation:',n,'/100')
    e=Enc(*grid(5,5))
    for s in ('glucose4','minisat22','lingeling'):
        with Solver(name=s,bootstrap_with=e.cl) as S: print('5x5',s,S.solve(),flush=True)
