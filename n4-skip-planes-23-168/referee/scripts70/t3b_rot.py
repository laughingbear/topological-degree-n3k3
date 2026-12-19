import random
from r70 import *
rng = random.Random(9)
for V in (7, 9, 11, 13, 15, 17):
    P = rec(V, rng)
    res = []
    for r in range(V):
        Pr = P[r:] + P[:r]
        res.append(hemisphere(altQ(Pr))[0] is not None)
    # central symmetry of the 2V-point set Q u -Q is automatic; is Q's vertex set itself symmetric?
    Q = altQ(P); sym = all(neg(q) in Q for q in Q)
    print(V, 'Q in open hemisphere for all', V, 'starting points:', all(res), res.count(True), ' Q vertex set centrally symmetric:', sym)
