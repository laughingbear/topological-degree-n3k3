"""Own descent-in-n estimator (UPPER bound on min_n N(n), N_fix, N'): many random starts, accept non-increasing moves, shrinking steps;
plus a second phase that restarts from the best cells with tiny steps.  usage: python3 -I descent.py map.npy starts steps [seed]"""
import sys, time, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *
fn, starts, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
rng = np.random.default_rng(seed); C = unit(np.load(fn)); V = len(C)
Nrm, FACE, PAT = face_data(C); pos = signs(C) > 0; RS = RowStructure(V)
def allN(X):
    sg = np.sign(X @ Nrm.T).astype(np.int8); W = W_from_signs(sg, FACE, PAT); return RS.counts(W, pos)
t0 = time.time(); results = {}
for which, name in ((0, 'N'), (1, 'N_fix'), (2, "N'")):
    x = unit(rng.standard_normal((starts, 4))); cur = allN(x)[which]; sig = 0.6
    for it in range(steps):
        y = unit(x + sig * rng.standard_normal(x.shape)); v = allN(y)[which]; acc = v <= cur; x[acc] = y[acc]; cur[acc] = v[acc]
        if it % 30 == 29: sig = max(sig * 0.6, 1e-4)
    # phase 2: from the best 50 points, 300 tiny-step moves
    order = np.argsort(cur)[:50]; x2 = x[order].copy(); c2 = cur[order].copy()
    for it in range(300):
        y = unit(x2 + 1e-3 * rng.standard_normal(x2.shape)); v = allN(y)[which]; acc = v <= c2; x2[acc] = y[acc]; c2[acc] = v[acc]
    u, c = np.unique(cur, return_counts=True)
    results[name] = (int(min(cur.min(), c2.min())), x2[np.argmin(c2)])
    print(f"{fn}: V={V} descent upper estimate of min {name} = {results[name][0]} (phase-1 distribution {dict(zip(u.tolist(), c.tolist()))}); best direction {np.round(results[name][1], 5).tolist()}; [{time.time()-t0:.0f}s]", flush=True)
