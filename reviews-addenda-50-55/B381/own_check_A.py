# B381 own checker for class (A). Written before reading the author's programs.
# check(m, start_diagonals, flips, members, labels): corners are labels in cyclic order.
# flips: list of (removed diagonal, new diagonal) or just removed diagonal (new one is computed).
import sys, json, itertools
def check(m, start, flips, members, verbose=True):
    side = lambda a,b: (b-a) % m in (1, m-1)
    norm = lambda a,b: (a,b) if a<b else (b,a)
    def crosses(d,e):
        a,b = d; c,dd = e
        if len({a,b,c,dd})<4: return False
        return (a<c<b) != (a<dd<b)
    T = set(norm(*d) for d in start)
    assert len(T)==m-3, "start has %d diagonals, need %d"%(len(T),m-3)
    for d in T:
        assert 0<=d[0]<d[1]<m and not side(*d), "bad diagonal %s"%(d,)
    for d,e in itertools.combinations(T,2):
        assert not crosses(d,e), "start diagonals cross %s %s"%(d,e)
    has = lambda a,b: side(a,b) or norm(a,b) in T
    def triangles():
        out=set()
        nb={v:set() for v in range(m)}
        for a in range(m):
            nb[a].add((a+1)%m); nb[(a+1)%m].add(a)
        for a,b in T: nb[a].add(b); nb[b].add(a)
        for a in range(m):
            for b in nb[a]:
                if b>a:
                    for c in nb[a]&nb[b]:
                        if c>b: out.add((a,b,c))
        return out
    occ = triangles()
    assert len(occ)==m-2, "start is not a triangulation"
    removed=set(); everflipped=set(); quad_twice=False
    for step,f in enumerate(flips):
        if isinstance(f[0],(list,tuple)): old=norm(*f[0]); new=norm(*f[1])
        else: old=norm(*f); new=None
        assert old in T, "step %d: diagonal %s not present"%(step,old)
        a,c=old
        ap=[x for x in range(m) if x not in old and has(a,x) and has(x,c)]
        assert len(ap)==2, "step %d: %d apexes"%(step,len(ap))
        b,d=ap
        assert (a<b<c)!=(a<d<c), "step %d: apexes on the same side"%step
        comp=norm(b,d)
        if new is not None: assert new==comp, "step %d: stated new diagonal %s, true %s"%(step,new,comp)
        assert comp not in removed, "step %d: diagonal %s COMES BACK"%(step,comp)
        q=tuple(sorted((a,b,c,d)))
        if q in everflipped: quad_twice=True
        everflipped.add(q)
        T.remove(old); T.add(comp); removed.add(old)
        occ.add(tuple(sorted((a,b,d)))); occ.add(tuple(sorted((b,c,d))))
    assert len(triangles())==m-2
    mem=[tuple(sorted(t)) for t in members]
    assert len(set(mem))==len(mem), "repeated member"
    for t in mem: assert t in occ, "member %s does not occur"%(t,)
    pairs=set()
    for t in mem:
        for p in itertools.combinations(t,2):
            assert p not in pairs, "pair %s in two members"%(p,)
            pairs.add(p)
    return dict(m=m, flips=len(flips), members=len(mem), occ=len(occ), quad_twice=quad_twice)
if __name__=="__main__":
    # separating example: hexagon 0..5
    try:
        check(6,[(1,3),(3,5),(1,5)],[((1,3),(2,5)),((3,5),(2,4)),((2,5),(1,4)),((2,4),(1,3))],[])
        print("example: no violation found ??")
    except AssertionError as e:
        print("example hexagon: (A) violated as claimed:",e)
    # same example with the come-back test switched off: do four corners flip twice?
    T={(1,3),(3,5),(1,5)}; quads=[]
    for old,new in [((1,3),(2,5)),((3,5),(2,4)),((2,5),(1,4)),((2,4),(1,3))]:
        quads.append(tuple(sorted(set(old)|set(new))))
    print("example quads:",quads,"all different:",len(set(quads))==len(quads))
    r=check(6,[(1,3),(3,5),(1,5)],[((1,3),(2,5)),((3,5),(2,4)),((2,5),(1,4))],[])
    print("first three flips legal:",r)
