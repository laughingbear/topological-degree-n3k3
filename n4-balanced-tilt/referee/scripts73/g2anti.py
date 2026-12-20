import random, time
from fractions import Fraction as Fr
from t73a import *
from r69 import randP
rng = random.Random(11); t0 = time.time(); worst = None; n_ = 0; hist = {}
while time.time() - t0 < 240:
    n = rng.randint(4, 14); H = randP(n, rng)
    sph = [prim(gcross(H[j], H[(j+1) % n], rand_vec(rng, 10**6))) for j in range(n)]
    K = pert([neg(p) for p in H], rng)
    try:
        lk = lk_fan(poly_edges(H), poly_edges(K)); c = sum(ncross(s, poly_edges(K)) for s in sph)
    except Degenerate: continue
    n_ += 1; e = abs(lk) - Fr(c, 2)
    if worst is None or e > worst[0]: worst = (e, n, lk, c)
print('GUESS 2 with K = -H (random spheres through edges):', n_, 'cases; max |x(H)| - 1/2 sum c_j =', worst)
