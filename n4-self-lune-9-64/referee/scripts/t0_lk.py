# validate lk_fan (symmetry, vs join count) and determine join sign s: join_count(A,B,c) = s*lk(A,aB)
import random, sys
from core import *
rng = random.Random(67)
signs=set(); n=0; nz=0
for _ in range(400):
    L, m = rng.randint(3,7), rng.randint(3,7)
    A = [rand_vec(rng,50) for _ in range(L)]; B=[rand_vec(rng,50) for _ in range(m)]
    try:
        EA, EB = poly_edges(A), poly_edges(B)
        l1 = lk_fan(EA, EB); l2 = lk_fan(EB, EA)
        laB = lk_fan(EA, poly_edges([neg(p) for p in B]))
        c1 = rand_vec(rng,10**6); c2 = rand_vec(rng,10**6)
        j1 = join_count(EA, EB, c1); j2 = join_count(EA, EB, c2)
    except Degenerate:
        continue
    assert l1 == l2, (l1,l2)
    assert j1 == j2
    n+=1
    if laB: nz+=1; signs.add(j1//laB if j1 % laB==0 else ('bad',j1,laB))
    else: assert j1==0
print(n, nz, signs)
