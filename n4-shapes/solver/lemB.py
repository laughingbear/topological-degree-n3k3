# Pattern-level checks of the per-piece lemmas of Theorem B (cold-reviewed encoder pat.Enc.fan, side +1).
#  L1 (end): Q_1 <= 2*ceil((l-2)/2) + 2(n-l+2-2k) + 2k - |E1|, E1 = {z : s{y1,y2,z-1,z} = s{y1,y2,z,z+1}}; same for Q_l with edge (y_{l-1},y_l)
#  L2 (interior): Q_j <= n+1-k-inner_j (k>=1),  <= 2*ceil((n-inner_j)/2) (k=0),  inner_j = (l-j-2)^+ + (j-3)^+
#  L3: B_z <= V-3-k - #{block edges i : s{y_i,y_{i+1},z-1,z} != s{y_i,y_{i+1},z,z+1}}
import sys, itertools, math, random
import os; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-sparse-and-V14','solver')]  # own folder; pat.py of addendum 7
import pat
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pieces import pieces
def mk(V):
    class E(pat.Enc):
        def piece(s,T):
            lits=[];nm=0
            for c,u,N,sd in T:
                for _ in range(c):
                    P,M=s.fan(u%V,tuple(sorted(x%V for x in N)),1); lits+=P+[-q for q in M]; nm+=len(M)
            return lits,nm
        def ge(s,pc,K):
            lits,nm=pc; bd=K+nm
            if bd<=0: return []
            if bd>len(lits): return [[]]
            c=CardEnc.atleast(lits=lits,bound=bd,top_id=s.n,encoding=EncType.totalizer); s.n=max(s.n,c.nv); return c.clauses
    return E(V)
def sat(V, f):
    e=mk(V); cl=f(e); s=Cadical153(bootstrap_with=e.cl+cl); r=s.solve(); s.delete(); return r
def facet_eq(e,V,a,c,z,eq):   # clauses: s{a,c,z-1,z} == (or !=) s{a,c,z,z+1}
    x=e.lit(tuple(t%V for t in (a,c,z-1,z))); y=e.lit(tuple(t%V for t in (a,c,z,z+1)))
    return [[-x,y],[x,-y]] if eq else [[x,y],[-x,-y]]
def check(V,K,Z,res):
    n=V-4; l=len(K); k=len(Z); P=pieces(K,Z); y1,y2=K[0],K[1]; yl1,yl=K[-2],K[-1]
    c=math.ceil((l-2)/2); base_end=2*c+2*(n-l+2-2*k)+2*k
    for name,(a,cc) in (('Q1',(y1,y2)),(f'Q{l}',(yl1,yl))):
        for E1 in itertools.chain.from_iterable(itertools.combinations(Z,r) for r in range(k+1)):
            bnd=base_end-len(E1)
            f=lambda e,bd: sum((facet_eq(e,V,a,cc,z,z in E1) for z in Z),[])+e.ge(e.piece(P[name]),bd)
            over=sat(V,lambda e: f(e,bnd+1)); at=sat(V,lambda e: f(e,bnd))
            res.append((f'V={V} K={K} Z={Z} L1 {name} E={list(E1)}: bound {bnd}', (not over), at))
    for j in range(2,l):
        inner=max(0,l-j-2)+max(0,j-3); bnd=(n+1-k-inner) if k>=1 else 2*math.ceil((n-inner)/2)
        over=sat(V,lambda e: e.ge(e.piece(P[f'Q{j}']),bnd+1)); at=sat(V,lambda e: e.ge(e.piece(P[f'Q{j}']),bnd))
        res.append((f'V={V} K={K} Z={Z} L2 Q{j}: bound {bnd}', (not over), at))
    edges=[(K[i],K[i+1]) for i in range(l-1)]
    for z in Z:
        for pat_ in itertools.product((True,False),repeat=l-1):
            bnd=V-3-k-sum(1 for t in pat_ if not t)
            f=lambda e,bd: sum((facet_eq(e,V,a,cc,z,t) for (a,cc),t in zip(edges,pat_)),[])+e.ge(e.piece(P[f'B{z}']),bd)
            over=sat(V,lambda e: f(e,bnd+1))
            res.append((f'V={V} K={K} Z={Z} L3 B{z} eq={pat_}: bound {bnd}', (not over), None))
def placements(V,l,k,rng,m):
    cand=list(range(l+2,V-2)); out=set()
    for _ in range(200):
        Z=tuple(sorted(rng.sample(cand,k)))
        if all((a-c)%V not in (1,V-1) for a,c in itertools.combinations(Z,2)): out.add(Z)
        if len(out)>=m: break
    return sorted(out)
if __name__=='__main__':
    rng=random.Random(1); res=[]
    for V in map(int,sys.argv[1:]):
        b=(V-3)//2
        for l in range(3,min(6,b+2)):
            for k in range(0,3):
                if l+k>b+1: continue
                for Z in (placements(V,l,k,rng,2) if k else [()]):
                    check(V,list(range(l)),list(Z),res)
        bad=[r for r in res if not r[1] or r[2] is False]
        print(f'V={V}: checks so far {len(res)}; bound violated or not attained: {len(bad)}', [r[0] for r in bad[:5]], flush=True)
    sharp=sum(1 for r in res if r[2]); print('attained (sharp) among L1/L2 checks:', sharp, 'of', sum(1 for r in res if r[2] is not None))
    for r in res: print(r[0], 'OK' if r[1] else 'VIOLATED', '' if r[2] is None else ('attained' if r[2] else 'not attained'))
