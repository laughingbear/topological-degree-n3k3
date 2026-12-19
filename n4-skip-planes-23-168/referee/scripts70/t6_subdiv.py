# Fable §4 end: subdivide m edges of a record at interior parameter t; report x, x2, b, x2-b, sigma
import sys, random, math
from r70 import *
rng = random.Random(int(sys.argv[1]))
def subdiv(n, m, t, rng):
    P = rec(n, rng); idx = set(rng.sample(range(n), m)); out = []
    for k in range(n):
        p, q = P[k], P[(k+1) % n]; out.append(p)
        if k in idx:
            v = [(1-t)*a + t*b for a, b in zip(p, q)]; nv = math.sqrt(sum(c*c for c in v))
            out.append(tuple(int(round(S*c/nv)) + rng.randint(-200, 200) for c in v))
    return out
print('n m V t | x x2 b x2-b(x>=0) sigma halfsummin')
worst = None
for n in (9, 11, 13, 15):
    for m in sorted(set([1, 2, n//3, n//2, n])):
        if n + m > 24: continue
        for t in (0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9):
            P = subdiv(n, m, t, rng)
            try: R = lemmaS(P)
            except Degenerate: continue
            s = 1 if R['x'] >= 0 else -1; d = s*R['x2'] - R['b']
            worst = d if worst is None else max(worst, d)
            print(n, m, len(P), t, '|', R['x'], R['x2'], R['b'], d, R['sigma'], R['halfsummin'], flush=True)
print('max x2 - b over subdivided records:', worst)
