# Simulated annealing for real point configurations whose half-space set U of size h reaches the bound f_b(h)
# (hard controls).  Usage: python3 climb2.py V h seconds seed  -> appends integer configurations to out/extremal.json
import sys, json, time, itertools, os
import numpy as np
from myref import facets, lift, twist, deg, det4, randu
import random
V, h, TL, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
b = (V - 3) // 2; f = h * b - h * (h - 1) // 2; nrng = np.random.default_rng(seed); rng = random.Random(seed)
Fa = np.array(facets(V)); t0 = time.time(); best = 0; found = []
def val(P, sg):
    C = np.hstack([P, np.ones((V, 1))]) * sg; M = C[Fa].transpose(0, 2, 1)
    lam = np.linalg.solve(M, np.broadcast_to(nrng.standard_normal(4), (len(Fa), 4))[..., None])[..., 0]
    return abs(int((np.sign(np.linalg.det(M)) * (lam > 0).all(1)).sum()))
while time.time() - t0 < TL and len(found) < 3:
    U = tuple(sorted(nrng.choice(V, h, replace=False).tolist())); sg = np.ones((V, 1)); sg[list(U)] = -1
    P = nrng.standard_normal((V, 3)); s = val(P, sg); T = 0.35; it = 0
    while s < f and it < 60000 and time.time() - t0 < TL:
        it += 1; T = max(0.02, T * 0.99993)
        P2 = P.copy(); P2[nrng.integers(V)] += nrng.choice([1.0, 0.4, 0.15, 0.05]) * nrng.standard_normal(3); s2 = val(P2, sg)
        if s2 >= s or nrng.random() < np.exp((s2 - s) / T): P, s = P2, s2
    best = max(best, s)
    if s >= f:
        Pi = [tuple(int(round(x * 5000)) for x in p) for p in P]; Li = lift(Pi)
        if all(det4([Li[k] for k in S]) != 0 for S in itertools.combinations(range(V), 4)) and abs(deg(twist(Li, U), randu(rng))) == s:
            found.append({'V': V, 'h': h, 'U': list(U), 'absdeg': s, 'f': f, 'P': Pi}); print('found', V, h, U, s, f'{time.time()-t0:.0f}s', flush=True)
print(f'V={V} h={h}: bound f={f}; best |deg| reached {best}; configurations at the bound: {len(found)}', flush=True)
path = 'out/extremal.json'; old = json.load(open(path)) if os.path.exists(path) else []
json.dump(old + found, open(path, 'w'))
