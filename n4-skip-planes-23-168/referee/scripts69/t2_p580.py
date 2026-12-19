import json, random
from r69 import *
rng = random.Random(7)
for V, P in json.load(open('/home/claude/p577/p580_B0_nonconvex.json')):
    P = [tuple(p) for p in P]; U = altQ(P)
    A, B = AB_counts(P); hU = hemisphere(U); hG = hemisphere(P)
    R = full(P, rng); RU = full(U, rng)
    print(V, 'B', B, 'U hemisphere:', hU, ' Gamma hemi:', hG[0] is not None)
    print('   Gamma x y z wt a b', R['x'], R['y'], R['z'], R['wt'], R['a'], R['b'], '| U x y z wt a b', RU['x'], RU['y'], RU['z'], RU['wt'], RU['a'], RU['b'])
