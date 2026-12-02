import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# adversarial labelings (hill climbing with restarts, objective = number of covering half-space sets, to be driven to 0) for a configuration
import sys, json, random, numpy as np, time
import cover
from survey import family
def isBstar(U,V):
    from survey import blocks, dist_set
    bl=blocks(tuple(U),V); big=[[(s+i)%V for i in range(L)] for s,L in bl if L>=2]; sing=[[s] for s,L in bl if L==1]
    if not big: return False
    if any(dist_set(A,B,V)<4 for i,A in enumerate(big) for B in big[i+1:]): return False
    return all(dist_set(z,B,V)>=3 for z in sing for B in big)
def isBp(U,V):
    import math
    fam=family(tuple(U),V)
    if fam is None or fam[1]<3: return False
    l=fam[0]; k=len(U)-l; n=V-4; c=math.ceil((l-2)/2)
    if l==2: return True          # Theorem Q
    return 4*c+3*k*(l-2)+l*l-(l-2)*n-6 <= 3
def isB(U,V):
    fam=family(tuple(U),V)
    return fam is not None and fam[1]>=3
from hs import *
def setup(C, allowed=('h<=2','P','Q')):
    V=len(C); b=(V-3)//2; D=(V-1)*(V-3)//8
    H=[sorted(U) for U in halfspace_sets(C,b+1)]
    good={}
    def g(mask):
        if mask not in good:
            U=frozenset(i for i in range(V) if mask>>i&1); p=cover.proved(U,V)
            good[mask]= (p in allowed) or ('Pp' in allowed and cover.bound(U,V)[0]<=D) or ('B' in allowed and isB(U,V)) or ('Bs' in allowed and isBstar(U,V)) or ('Bp' in allowed and isBp(U,V))
        return good[mask]
    return V,H,g
def ncov(perm,H,g):
    return sum(g(sum(1<<perm[k] for k in U)) for U in H)
def search(C, restarts, iters, rng, allowed=('h<=2','P','Q')):
    V,H,g=setup(C,allowed); best=None
    for r in range(restarts):
        perm=list(range(V)); rng.shuffle(perm); c=ncov(perm,H,g)
        for it in range(iters):
            i,j=rng.sample(range(V),2); p2=perm[:]; p2[i],p2[j]=p2[j],p2[i]
            if rng.random()<0.3:   # also try 3-cycles
                k=rng.randrange(V); p2[j],p2[k]=p2[k],p2[j]
            c2=ncov(p2,H,g)
            if c2<=c: perm,c=p2,c2
            if c==0: break
        if best is None or c<best[0]: best=(c,perm[:])
        if c==0: break
    return best, len(H)
if __name__=='__main__':
    V=int(sys.argv[1]); restarts=int(sys.argv[2]); iters=int(sys.argv[3]); seed=int(sys.argv[4]); src=sys.argv[5] if len(sys.argv)>5 else 'trig'
    allowed=tuple(sys.argv[6].split(',')) if len(sys.argv)>6 else ('h<=2','P','Q')
    rng=random.Random(seed); t0=time.time()
    confs=[trigmap(V)] if src=='trig' else json.load(open(src))
    for i,C in enumerate(confs):
        (c,perm),nH=search(C,restarts,iters,rng,allowed)
        print(f'V={V} {src}#{i} seed={seed} allowed={allowed}: fewest covering half-space sets over adversarial labelings = {c} (of {nH}); labeling {perm}; {time.time()-t0:.0f} s',flush=True)
