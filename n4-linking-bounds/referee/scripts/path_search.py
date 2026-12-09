
# path_search.py -- real vectors: largest gain of an open path of k columns over a base n-gon (annealing; base and columns free).
# usage: path_search.py n kmin kmax R steps     (n = 6: law L_2(k) = floor((3k+2)/2);  n = 8: L_3(k) = 3 floor((k+2)/2) + floor((k-1)/2))
import sys, json, itertools, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
n, kmin, kmax, R, steps = (int(x) for x in sys.argv[1:6]); rng = np.random.default_rng(100 + n); j = n // 2 - 1; out = {}
def pat_gain(A, C):
    S = np.stack([np.stack([sink(A[:, 0], A[:, i], A[:, i + 1], C[:, t], C[:, t + 1]) for i in range(1, n - 1)], 1) for t in range(C.shape[1] - 1)], 1)   # (R, k, rows)
    return S, S.sum((1, 2))
for k in range(kmin, kmax + 1):
    A = rng.standard_normal((R, n, 4)); C = rng.standard_normal((R, k + 1, 4)); S, g = pat_gain(A, C); best = g.copy(); bA = A.copy(); bC = C.copy()
    for s in range(steps):
        T = 0.5 * (0.03 / 0.5) ** (s / steps); A2 = A.copy(); C2 = C.copy(); sc = rng.choice([0.03, 0.1, 0.3, 1.0], R)[:, None]
        if rng.random() < n / (n + k + 1): v = rng.integers(n); A2[:, v] += sc * rng.standard_normal((R, 4))
        else: v = rng.integers(k + 1); C2[:, v] += sc * rng.standard_normal((R, 4))
        S2, g2 = pat_gain(A2, C2); acc = (g2 >= g) | (rng.random(R) < np.exp(np.minimum(g2 - g, 0) / T)); A[acc] = A2[acc]; C[acc] = C2[acc]; g = np.where(acc, g2, g)
        imp = g > best; best[imp] = g[imp]; bA[imp] = A[imp]; bC[imp] = C[imp]
    i = int(np.argmax(best)); U = np.vstack([bA[i], bC[i]]); U /= np.linalg.norm(U, axis=1, keepdims=True); S, g = pat_gain(U[None, :n], U[None, n:])
    pats = '|'.join(''.join('+' if x > 0 else '-' if x < 0 else '.' for x in row) for row in S[0]); md = min(abs(np.linalg.det(U[list(q)])) for q in itertools.combinations(range(len(U)), 4))
    law = j * ((k + 2) // 2) + (k - 1) // 2; out[k] = dict(gain=int(g[0]), law=law, patterns=pats, vectors=U.tolist(), min_abs_det=float(md))
    print(f'n={n} k={k}: largest real path gain found {int(g[0])}; law L_{j}({k}) = {law}; patterns {pats}; min |det| over all 4-subsets {md:.1e}', flush=True)
json.dump(out, open(f'real_paths_n{n}.json', 'w'))
