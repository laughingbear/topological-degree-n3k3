# striped sphere K(m): paths a_1..a_N, b_1..b_N (N=2m+1), stripe corners c_0..c_m, outer corner o
import itertools
from collections import defaultdict
def build(m, flips='outer'):
    N=2*m+1
    A=[('a',i) for i in range(1,N+1)]; B=[('b',j) for j in range(1,N+1)]
    C=[('c',k) for k in range(m+1)]; O=('o',0)
    F=set()
    def bd(tets):
        cnt=defaultdict(int)
        for t in tets:
            for f in itertools.combinations(sorted(t),3): cnt[f]+=1
        assert max(cnt.values())<=2
        return [f for f in cnt if cnt[f]==1]
    allt=[]; bands=defaultdict(list)
    for i in range(1,N):
        for j in range(1,N):
            t=(('a',i),('a',i+1),('b',j),('b',j+1)); allt.append(t); bands[(i+j)//4].append(t)
    assert set(bands)==set(range(m+1))
    for k,ts in bands.items():
        for f in bd(ts): F.add(frozenset(f+(('c',k),)))
    for f in bd(allt): F.add(frozenset(f+(O,)))
    mem=[(('a',i),('b',j),('c',(i+j)//4)) for i in range(1,N) for j in range(1,N) if (i+j)%4==0]
    if flips:
        for k in range(m):
            s=4*k+3
            if s<=N:            # triangle a_1 b_(s-1).. : squares (0?)
                pass
            # shared triangle of stripes k,k+1 : a_i b_j b_(j+1) with (i-1,j) sum 4k+3 and (i,j) sum 4k+4,  i+j=4k+4
            #                     or a_i a_(i+1) b_j with (i,j-1),(i,j), i+j=4k+4
            cand=[]
            if 4*k+4-1<=N-1+0 and False: pass
            # outer route: as close to the corner (1,N) as possible
            for i in range(1,N+1):
                j=4*k+4-i
                if 2<=i<=N-1 and 1<=j<=N-1: cand.append((i-0.5*0,('a',i),('b',j),('b',j+1)))
                if 1<=i<=N-1 and 2<=j<=N-1: cand.append((i,('a',i),('a',i+1),('b',j)))
            cand.sort(key=lambda c:c[0])
            c=cand[0] if flips=='outer' else cand[len(cand)//2]
            t=frozenset(c[1:]); x,y=('c',k),('c',k+1)
            assert t|{x} in F and t|{y} in F
            F.remove(t|{x}); F.remove(t|{y})
            for e in itertools.combinations(t,2): F.add(frozenset(e)|{x,y})
    return dict(m=m,N=N,A=A,B=B,C=C,O=O,F=F,mem=mem,V=A+B+C+[O])
def faces(F):
    S=[set(),set(),set(),set(F)]
    for f in F:
        for d in (1,2,3):
            for g in itertools.combinations(f,d): S[d-1].add(frozenset(g))
    return S
class Test:
    """acyclic test of induced subcomplexes, homology mod 2 and via collapsing"""
    def __init__(s,V,F):
        s.idx={v:i for i,v in enumerate(V)}; s.S=faces(F)
        s.masks=[]
        for d in range(4):
            s.masks.append([sum(1<<s.idx[v] for v in f) for f in s.S[d]])
    def mask(s,W): return sum(1<<s.idx[v] for v in W)
    def betti(s,W):
        W=s.mask(W); L=[[f for f in s.masks[d] if f&~W==0] for d in range(4)]
        rk=[0]*5
        for d in (1,2,3):
            pos={f:i for i,f in enumerate(L[d-1])}
            piv={}; r=0
            for f in L[d]:
                c=0; g=f
                while g:
                    b=g&-g; g^=b; c^=1<<pos[f^b]
                while c:
                    h=c.bit_length()
                    if h in piv: c^=piv[h]
                    else: piv[h]=c; r+=1; break
            rk[d]=r
        return tuple(len(L[d])-rk[d]-rk[d+1] for d in range(4))
    def good(s,W): return s.betti(W)==(1,0,0,0)
def checksphere(K):
    S=faces(K['F']); V=K['V']
    cnt=defaultdict(int)
    for f in K['F']:
        for g in itertools.combinations(f,3): cnt[frozenset(g)]+=1
    assert set(cnt.values())=={2}
    for v in V: # links are 2-spheres
        L=[f-{v} for f in K['F'] if v in f]; e=set();vs=set()
        for t in L:
            vs|=t
            for g in itertools.combinations(t,2): e.add(frozenset(g))
        assert len(vs)-len(e)+len(L)==2
        # connected edge links
    for e in S[1]:
        L=[f-e for f in K['F'] if e<=f]; adj=defaultdict(list)
        for x in L:
            p,q=x; adj[p].append(q); adj[q].append(p)
        assert all(len(z)==2 for z in adj.values())
        st=next(iter(adj)); seen={st}; q=[st]
        while q:
            u=q.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); q.append(w)
        assert len(seen)==len(adj)
    # members are faces, edge-disjoint
    used=set()
    for t in K['mem']:
        assert frozenset(t) in S[2]
        for g in itertools.combinations(t,2):
            assert g not in used; used.add(g)
    return len(V),len(S[1]),len(S[2]),len(S[3]),len(K['mem'])
