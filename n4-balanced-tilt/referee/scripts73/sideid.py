"""Section 5: does a sign choice q'_j = +-q_j exist with {q'_{j-1}, h_j, q'_j} in an open half of G_j for all j (needed for dSum T_j = H - H1 exactly)?"""
import random, itertools
from t73lib import *
from r69 import randP
rng = random.Random(5); tot = 0; ok = 0; dist = {}
def halfok(u, h, w, n1, n2):
    d = [sg(det4(a, b, n1, n2)) for a, b in ((u, h), (h, w), (w, u))]
    if 0 in d: raise Degenerate
    return not (d[0] == d[1] == d[2])
for t in range(400):
    n = rng.randint(3, 10); H = randP(n, rng)
    sph = [prim(gcross(H[j], H[(j+1) % n], rand_vec(rng, 10**6))) for j in range(n)]
    try:
        q = [prim(gcross(sph[j-1], sph[j], sph[(j+1) % n])) for j in range(n)]   # q_j in S_{j-1} cap S_j cap S_{j+1}
        found = False; best = n
        for sgn in itertools.product((1, -1), repeat=n):
            qp = [scal(s, v) for s, v in zip(sgn, q)]
            bad = sum(1 for j in range(n) if not halfok(qp[j-1], H[j], qp[j], sph[j-1], sph[j]))
            best = min(best, bad)
            if bad == 0: found = True; break
    except Degenerate: continue
    tot += 1; ok += found; dist[best] = dist.get(best, 0) + 1
print('random H with random edge spheres:', tot, 'cases; exact sign choice exists in', ok, '; distribution of min #bad vertices', sorted(dist.items()))
