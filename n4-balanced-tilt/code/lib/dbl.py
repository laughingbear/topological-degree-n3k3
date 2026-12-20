import math, random
from r70 import *
def doubled(n, m, rng, eps=1e-3, mode='rand', base=None):
    """record n-gon (torus) with m of its vertices doubled (p -> p, p'), p' = p + eps*(direction)."""
    Pp = base if base is not None else rec(n, rng)
    idx = sorted(rng.sample(range(n), m)) if m < n else list(range(n))
    out = []
    for k in range(n):
        p = Pp[k]; out.append(p)
        if k in idx:
            q = Pp[(k+1) % n]
            if mode == 'rand': d = [rng.gauss(0, 1) for _ in range(4)]
            elif mode == 'next': d = [(qq - pp)/S + 0.3*rng.gauss(0, 1) for pp, qq in zip(p, q)]
            nd = math.sqrt(sum(t*t for t in d))
            out.append(tuple(int(round(pp + eps*S*t/nd)) for pp, t in zip(p, d)))
    return out
