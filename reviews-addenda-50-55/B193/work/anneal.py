# simulated annealing for large |degree| (only to produce stress maps; results are checked exactly afterwards)
import math, random
from itertools import combinations
from geo import *
def make_deg(K, u):
    def deg(Cm):
        d = 0
        for f, o in K.items():
            cs = coeff_signs(Cm, f, u)
            if 0 in cs: return None
            if min(cs) > 0: d += o*Cm.phi(f)
        return d
    return deg
def anneal(rng, cfg, steps, T0=1.5, sc=1000):
    V = cfg.n; K = cfg.facets(range(V))
    u = tuple(rng.randint(-10**6, 10**6) for _ in range(4))
    deg = make_deg(K, u)
    while True:
        C = [tuple(rng.randint(-sc, sc) for _ in range(4)) for _ in range(V)]
        Cm = Map(C)
        if all(Cm.phi(t) != 0 for t in combinations(range(V), 4)):
            d = deg(Cm)
            if d is not None: break
    cur = d; best = (abs(d), list(C))
    for s in range(steps):
        T = T0*(1 - s/steps) + 0.05
        i = rng.randrange(V); old = C[i]
        if rng.random() < 0.7: C[i] = tuple(x + rng.randint(-sc//5, sc//5) for x in old)
        else: C[i] = tuple(rng.randint(-sc, sc) for _ in range(4))
        Cn = Map(list(C))
        if any(Cn.phi(t) == 0 for t in combinations(range(V), 4)): C[i] = old; continue
        dn = deg(Cn)
        if dn is None: C[i] = old; continue
        if abs(dn) >= abs(cur) or rng.random() < math.exp((abs(dn) - abs(cur))/T):
            cur = dn
            if abs(cur) > best[0]: best = (abs(cur), list(C))
        else: C[i] = old
    return best[0], Map(best[1])
if __name__ == '__main__':
    import time
    rng = random.Random(1)
    for V in [8, 10]:
        pts = [(t, t*t, t**3, t**4) for t in range(V)]
        cfg = Config(pts)
        t0 = time.time(); b, Cm = anneal(rng, cfg, 3000)
        print(V, b, 'floor V^2/8', V*V//8, 'time %.1f' % (time.time()-t0))
