import random
from r69 import *
rng = random.Random(3)
for V in range(8, 21, 2):
    for al in range(1, V//2+1):
        for be in range(0, al):
            P = screw(V, al, be, rng)
            try:
                A, B = AB_counts(P)
                if sum(B): continue
                R = full(P, rng); h = hemisphere(altQ(P))[0] is not None
            except Degenerate: continue
            print(V, (al, be), 'B=0  x', R['x'], 'y', R['y'], 'z', R['z'], 'wt', R['wt'], 'x2', R['x2'], 'y2', R['y2'], 'U-hemi', h, 'V^2/4', V*V//4)
