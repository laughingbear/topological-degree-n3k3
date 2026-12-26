import math, random
from itertools import combinations
from geo import *
def deg_of(cfg, K, Cm, u):
    d = 0
    for f, o in K.items():
        cs = coeff_signs(Cm, f, u)
        if 0 in cs: return None
        if min(cs) > 0: d += o*Cm.phi(f)
    return d
rng = random.Random(5)
for V in [8, 10, 12]:
    pts = [(t, t*t, t**3, t**4) for t in range(V)]
    cfg = Config(pts); K = cfg.facets(range(V))
    best = (0,)
    for a in range(1, V):
        for b in range(1, V):
            for sh in [0, 0.3]:
                C = [tuple(int(round(1000*x)) for x in (math.cos(2*math.pi*a*v/V+sh), math.sin(2*math.pi*a*v/V+sh), math.cos(2*math.pi*b*v/V+0.1), math.sin(2*math.pi*b*v/V+0.1))) for v in range(V)]
                C = [tuple(x + rng.randint(-7, 7) for x in c) for c in C]
                Cm = Map(C)
                if any(Cm.phi(t) == 0 for t in combinations(range(V), 4)): continue
                u = tuple(rng.randint(-10**6, 10**6) for _ in range(4))
                d = deg_of(cfg, K, Cm, u)
                if d is not None and abs(d) > best[0]: best = (abs(d), a, b, sh)
    print(V, 'best trig degree', best, 'V^2/8 =', V*V/8)
