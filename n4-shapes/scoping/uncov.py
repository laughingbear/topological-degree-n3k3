import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# Collect uncovered labelings of the deepest configuration (hand-proved shapes h<=2, P, Q, P'; optionally G) by adversarial search;
# for each: excess of the best proved bound over D, its degree, and the shape classes present.  Greedy hitting set of shape classes.
import sys, random, collections, json
from cover import *
from adv import setup, ncov
V=int(sys.argv[1]); R=int(sys.argv[2]); seed=int(sys.argv[3]); allowed=tuple(sys.argv[4].split(','))
b=(V-3)//2; D=(V-1)*(V-3)//8; rng=random.Random(seed)
C=trigmap(V); V_,H,g=setup(C,allowed)
found={}
for r in range(R):
    perm=list(range(V)); rng.shuffle(perm); c=ncov(perm,H,g)
    for it in range(4000):
        if c==0: break
        i,j=rng.sample(range(V),2); p2=perm[:]; p2[i],p2[j]=p2[j],p2[i]
        c2=ncov(p2,H,g)
        if c2<=c: perm,c=p2,c2
    if c==0:
        shapes=frozenset(canon(frozenset(perm[k] for k in U),V) for U in H)
        key=shapes
        if key not in found: found[key]=perm
print(f'V={V} allowed={allowed}: {R} restarts, distinct uncovered shape-families found: {len(found)}',flush=True)
rows=[]
for shapes,perm in found.items():
    best=min(bound_shape(V,s)[0] for s in shapes)
    Cl=[None]*V
    for k in range(V): Cl[perm[k]]=C[k]
    rows.append((best-D, Map(Cl).deg(rng), perm, shapes))
ex=collections.Counter(r[0] for r in rows); dg=collections.Counter(abs(r[1]) for r in rows)
print('  excess of best proved bound over D:',dict(sorted(ex.items())),' |deg| of these maps:',dict(sorted(dg.items())))
rem=[r[3] for r in rows]; hit=[]
while rem:
    cnt=collections.Counter(s for B in rem for s in B); s,cn=cnt.most_common(1)[0]
    hit.append((s,cn,bound_shape(V,s)[0])); rem=[B for B in rem if s not in B]
print('  greedy shapes (shape, #families covered, current proved bound):',hit[:10], f'... total {len(hit)}')
json.dump([{'excess':r[0],'deg':r[1],'perm':r[2]} for r in rows], open(f'uncov_{V}_{seed}.json','w'))
