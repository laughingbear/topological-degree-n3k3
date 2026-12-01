# the fan identities do not use the affine form: check on arbitrary integer maps in R^4 (needed for the reading of "no (R)" runs)
import random, itertools, collections
from myref import *
rng = random.Random(3); st = collections.Counter()
for V in (7, 8, 9, 10, 11):
    F = facets(V)
    for trial in range(6):
        while True:
            L = [tuple(rng.randint(-40, 40) for _ in range(4)) for _ in range(V)]
            if all(det4([L[k] for k in S]) != 0 for S in itertools.combinations(range(V), 4)): break
        chi = chirotope(L)
        for u in range(V):
            W = [(u + 1) % V, (u - 1) % V, (u + 2) % V, (u - 2) % V]
            for r in range(5):
                for N in itertools.combinations(W, r):
                    for side in (1, -1):
                        st[sum(fan_signs(chi, V, u, N, side, F)) == linkdeg(twist(L, N), u, randu(rng), F)] += 1
        for U in [(0, 1, 2), (0, 2, 4), (0, 1, 3)]:
            S = deg(L, randu(rng), F) - deg(twist(L, U), randu(rng), F)
            for p in itertools.permutations(U): st[('sum over ordering = deg L - deg L^(U)', sum(linkdeg(twist(L, p[:i]), p[i], randu(rng), F) for i in range(3)) == S)] += 1
print(dict(st))
