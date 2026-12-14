"""P435(e) (Opus 5.5): p435d.py + exact integer rounding (scales 1e3..1e15) tried whenever a float iterate has every sign right. Realisability search, vectors in R^3.
usage: python p435d.py N SEED SECONDS MASK... ; mask convention (lib420/P417): triple a<b<c at bit C(c,3)+C(b,2)+a, bit 1 = chi -1.
Hinge-loss descent on normalised vectors; a hit counts only after rounding to INTEGER coordinates and checking every determinant exactly."""
import sys, time, itertools, json
import numpy as np
from math import comb
N, seed, secs, masks = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4:]
T = list(itertools.combinations(range(N), 3)); A, B, C = (np.array(x) for x in zip(*T))
def chi_of(m): return np.array([-1 if (m >> (comb(c, 3) + comb(b, 2) + a)) & 1 else 1 for a, b, c in T])
def exact_ok(G, chi):
    for (a, b, c), s in zip(T, chi):
        M = [G[a], G[b], G[c]]
        d = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
             + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        if d == 0 or (d > 0) != (s > 0): return False
    return True
for h in masks:
    m = int(h, 16); chi = chi_of(m); rng = np.random.default_rng(seed); t0 = time.time(); best = (10**9, None); restarts = 0; found = None
    while time.time() - t0 < secs and found is None:
        restarts += 1; X = rng.normal(size=(N, 3)); lr = 0.05
        for it in range(4000):
            X /= np.linalg.norm(X, axis=1, keepdims=True)
            Xa, Xb, Xc = X[A], X[B], X[C]
            det = np.einsum('ij,ij->i', Xa, np.cross(Xb, Xc))
            viol = chi * det < 0.02
            nv = int((chi * det <= 0).sum())
            if nv < best[0]: best = (nv, restarts)
            if nv == 0:
                for scale in (10**3, 10**4, 10**6, 10**9, 10**12, 10**15):
                    G = [[int(round(v * scale)) for v in row] for row in X]
                    if exact_ok(G, chi): found = (G, scale, restarts, it); break
                if found: break
            if not viol.any():
                for scale in (10**3, 10**4, 10**6, 10**9):
                    G = [[int(round(v * scale)) for v in row] for row in X]
                    if exact_ok(G, chi): found = (G, scale, restarts, it); break
                break
            w = (chi * viol)[:, None]
            g = np.zeros_like(X)
            np.add.at(g, A, w * np.cross(Xb, Xc)); np.add.at(g, B, w * np.cross(Xc, Xa)); np.add.at(g, C, w * np.cross(Xa, Xb))
            X += lr * g + 1e-3 * rng.normal(size=X.shape) * (it % 500 == 499)
    rec = {'mask': h, 'seed': seed, 'seconds': round(time.time() - t0, 1), 'restarts': restarts, 'found': found is not None,
           'fewest_wrong_signs_seen': best[0]}
    if found: rec.update({'int_vectors': found[0], 'scale': found[1], 'restart': found[2], 'iter': found[3]})
    print(json.dumps(rec), flush=True)
