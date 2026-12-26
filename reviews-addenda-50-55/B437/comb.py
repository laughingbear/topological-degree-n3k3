# own check of the list S(V,m): closed, edges, degrees, vertex links spheres, manifold
import sys
from itertools import combinations
from collections import Counter,defaultdict
REM=lambda m:[(-2,-1,0,1),(-1,0,1,2),(-4,-3,0,1),(-3,-2,1,2),(-2,-1,1,2),(-m-1,-m,0,1),(-m+1,-m+2,1,2)]
ADD=lambda m:[(0,1,2,5),(-3,0,1,2),(-4,-2,0,1),(-1,0,2,4),(0,1,m,m+2),(-m-1,-1,0,1),(-m,-1,0,1)]
def orb(fs,V): return [frozenset((x+s)%V for x in f) for f in fs for s in range(0,V,2)]
def S(V,m):
    cyc={frozenset((i,(i+1)%V,j,(j+1)%V)) for i in range(V) for j in range(V)}; cyc={f for f in cyc if len(f)==4}
    r=orb(REM(m),V); a=orb(ADD(m),V)
    assert len(set(r))==len(r) or 0, ('rem repeats',V,m)
    assert set(r)<=cyc,('rem not cyclic',V,m)
    assert not(set(a)&cyc) and len(set(a))==len(a) and all(len(f)==4 for f in a),('add',V,m)
    return (cyc-set(r))|set(a)
def check(V,m):
    L=S(V,m); tri=Counter(frozenset(t) for f in L for t in combinations(f,3)); assert set(tri.values())=={2}
    ed=Counter(frozenset(t) for f in L for t in combinations(f,2)); assert len(ed)==V*(V-1)//2
    for v in range(V):   # link = connected 2-sphere with cyc links
        lk=[f-{v} for f in L if v in f]; e=Counter(frozenset(x) for t in lk for x in combinations(t,2))
        assert set(e.values())=={2} and (V-1)-len(e)+len(lk)==2
        for w in range(V):
            if w!=v:
                es=[tuple(t-{w}) for t in lk if w in t]; adj=defaultdict(list)
                for x,y in es: adj[x].append(y);adj[y].append(x)
                st=next(iter(adj));seen={st};q=[st]
                while q:
                    x=q.pop()
                    for y in adj[x]:
                        if y not in seen: seen.add(y);q.append(y)
                assert len(seen)==len(adj)
    dg=Counter(ed.values()); beta=sum(c for d,c in dg.items() if d!=4)
    return beta/V,{d:c/V for d,c in sorted(dg.items())},len(L)==V*(V-3)//2
if __name__=="__main__":
    for V in range(18,62,2):
        out=[]
        for m in range(7,V-8,2):
            try: b=check(V,m)
            except AssertionError as e: out.append((m,'FAIL',str(e)[:40])); continue
            if b[0]!=7.5 or not b[2]: out.append((m,b[0]))
        print(V,'exceptions',out,flush=True)
    print(check(60,51))
