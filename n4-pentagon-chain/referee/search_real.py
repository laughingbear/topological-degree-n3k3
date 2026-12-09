# search_real.py -- try to BREAK the bounds on real vectors.  Mode 'win': octagon + k+1 columns, k = 2..8, objective = total gain
# (bound 2k+2).  Mode 'lk': octagon or pentagon vs closed m-gon, m = 3..8, objective = |sink sum| (bound 2m resp. m); every
# best configuration is re-verified with the NON-SINK linking number (crossing count + Gauss sum, lk_tools.lk_nonsink).
# Search: random restarts (Gaussian, bunched, Hopf-winding seeds) + simulated annealing on vertex perturbations.
import numpy as np, sys, time
from lk_tools import sink_sum_window, sink_sum_closed, lk_nonsink
mode = sys.argv[1]; budget = float(sys.argv[2]) if len(sys.argv) > 2 else 60.0
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 2026)
def unit(X): return X / np.linalg.norm(X, axis=1, keepdims=True)
def winding(n, p, plane, eps):
    th = 2 * np.pi * p * np.arange(n) / n + rng.uniform(0, 2*np.pi); X = np.zeros((n, 4)); X[:, plane[0]] = np.cos(th); X[:, plane[1]] = np.sin(th)
    return unit(X + eps * rng.standard_normal((n, 4)))
def seed(n, m, closed):
    r = rng.integers(4)
    if r == 0: return unit(rng.standard_normal((n, 4))), unit(rng.standard_normal((m, 4)))
    if r == 1:
        A = unit(rng.standard_normal((n, 4))); return A, unit(A[0] + 0.4 * rng.standard_normal((m, 4)))
    p = int(rng.integers(1, (n - 1) // 2 + 1)); q = int(rng.integers(1, max(2, (m - 1) // 2 + 1)))
    A = winding(n, p, (0, 1), 0.05)
    if closed: B = winding(m, q, (2, 3), 0.05)
    else:  # open path along the orthogonal great circle with step angle close to pi
        th = np.cumsum(np.concatenate([[0], rng.uniform(0.6, 0.95, m - 1) * np.pi])); B = np.zeros((m, 4)); B[:, 2] = np.cos(th); B[:, 3] = np.sin(th); B = unit(B + 0.05 * rng.standard_normal((m, 4)))
    return A, B
def anneal(n, m, closed, obj, tlimit):
    best = -99; bestcfg = None; t_end = time.time() + tlimit
    while time.time() < t_end:
        A, B = seed(n, m, closed); cur = obj(A, B); T = 0.6; scale = 0.3
        for it in range(3000):
            A2, B2 = A.copy(), B.copy()
            if rng.random() < 0.5: i = rng.integers(n); A2[i] = unit((A2[i] + scale * rng.standard_normal(4))[None])[0]
            else: j = rng.integers(m); B2[j] = unit((B2[j] + scale * rng.standard_normal(4))[None])[0]
            v = obj(A2, B2)
            if v >= cur or rng.random() < np.exp((v - cur) / T): A, B, cur = A2, B2, v
            if cur > best: best, bestcfg = cur, (A.copy(), B.copy())
            T *= 0.999; scale = max(0.03, scale * 0.9995)
    return best, bestcfg
if mode == 'win':
    for k in range(2, 9):
        obj = lambda A, C: sink_sum_window(A, C)
        best, cfg = anneal(8, k + 1, False, obj, budget)
        print(f'octagon window k={k}: largest real total gain found {best} (bound 2k+2 = {2*k+2}, sign-map maximum L_3(k) = {2*k+1+(k%2==0)})', flush=True)
        np.save(f'/home/claude/ref/best_win_k{k}.npy', np.vstack(cfg))
else:
    n = 8 if mode == 'lk8' else 5
    for m in range(3, 9):
        obj = lambda A, B: abs(sink_sum_closed(A, B))
        best, cfg = anneal(n, m, True, obj, budget)
        A, B = cfg; lk, ok = lk_nonsink(A, -B, rng, nseg=300); S = sink_sum_closed(A, B)
        bound = 2 * m if n == 8 else m
        print(f'{n}-gon vs closed {m}-gon: largest |sink sum| found {best}; best config re-checked by crossing count: lk(A,-B) = {lk} (frames consistent {ok}), sink sum {S}; bound {bound}', flush=True)
        np.save(f'/home/claude/ref/best_lk{n}_m{m}.npy', np.vstack(cfg))
