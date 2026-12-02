import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# E1: deep configurations (Tukey depth of the origin = b or b+1) and ADVERSARIAL labelings.
# For a fixed vector configuration the half-space sets are fixed; the labeling (which vector is vertex k of C(V,4)) decides their shapes.
# margin(labeling) = D - min over half-space sets U (|U|<=b+1) of the hand-proved bound for U's shape.  margin < 0: not covered.
import sys, random, itertools, time
from cover import *
V=int(sys.argv[1]); seed=int(sys.argv[2]); b=(V-3)//2; D=(V-1)*(V-3)//8; rng=random.Random(seed)
def rand_conf():
    while True:
        C=[[rng.randint(-1000,1000) for _ in range(4)] for _ in range(V)]
        chi=chis(C)
        if True: return C,chi
def depth_of(C,chi): return min(len(U) for U in halfspace_sets(C,b+1,chi))
# 1) climb depth
C,chi=rand_conf(); d=depth_of(C,chi); t0=time.time()
while d<b+1 and time.time()-t0<60:
    C2=[list(r) for r in C]; k=rng.randrange(V); C2[k]=[rng.randint(-1000,1000) for _ in range(4)]
    try: chi2=chis(C2)
    except: continue
    if any(det4([C2[q] for q in S])==0 for S in itertools.combinations(range(V),4)): continue
    d2=depth_of(C2,chi2)
    if d2>=d: C,chi,d=C2,chi2,d2
H=[tuple(sorted(U)) for U in halfspace_sets(C,b+1,chi)]
def margin(perm):   # perm[k] = label of vector k
    best=None
    for U in H:
        L=frozenset(perm[k] for k in U); bd,src=bound(L,V)
        if best is None or bd<best[0]: best=(bd,src,canon(L,V))
    return D-best[0], best
# 2) random labelings
ms=[margin(rng.sample(range(V),V))[0] for _ in range(200)]
# 3) adversarial labeling: minimise margin by swaps
perm=list(range(V)); rng.shuffle(perm); mg,bs=margin(perm)
for it in range(3000):
    i,j=rng.sample(range(V),2); p2=perm[:]; p2[i],p2[j]=p2[j],p2[i]; m2,b2=margin(p2)
    if m2<=mg: perm,mg,bs=p2,m2,b2
# degree of the adversarial labeling
Cl=[None]*V
for k in range(V): Cl[perm[k]]=C[k]
dg=Map(Cl).deg(rng)
print(f'V={V} seed={seed}: depth {d} (b={b}); #halfspace sets<=b+1: {len(H)}; random labelings: min margin {min(ms)}, uncovered {sum(m<0 for m in ms)}/200; '
      f'ADVERSARIAL labeling: margin {mg} (best proved set {bs}); its deg = {dg} (D = {D})', flush=True)
import json; json.dump({'V':V,'seed':seed,'C_labeled':Cl,'margin':mg,'deg':dg,'depth':d}, open(f'adv_{V}_{seed}.json','w'))
