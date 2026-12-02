import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# For random labelings of the deepest configuration: excess := (min over half-space sets U, |U|<=b+1, of the hand-proved bound) - D.
# excess <= 0: covered.  Distribution over random labelings, and the shape attaining the best bound.
import sys, random, collections
from cover import *
V=int(sys.argv[1]); n=int(sys.argv[2]); b=(V-3)//2; D=(V-1)*(V-3)//8; rng=random.Random(5)
C=trigmap(V); H=[tuple(U) for U in halfspace_sets(C,b+1)]
dist=collections.Counter(); srcs=collections.Counter()
for t in range(n):
    perm=list(range(V)); rng.shuffle(perm)
    best=min((bound(frozenset(perm[k] for k in U),V) for U in H), key=lambda x:x[0])
    dist[best[0]-D]+=1; srcs[best[1]]+=1
print(f'V={V} D={D}: excess distribution over {n} random labelings {dict(sorted(dist.items()))}; source of best bound {dict(srcs)}',flush=True)
