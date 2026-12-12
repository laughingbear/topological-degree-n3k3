"""P361: how large can U (and U_free) be for REAL paths?  F* implies U_free <= k^2 (U_free = crossing pairs (i,j), 3 <= i, j <= n-2,
j - i >= 5), because eta = iota on free pairs and 0 elsewhere is feasible for the F* LP.  Simulated annealing on point positions.
Usage: maxU.py N seed secs obj(U|Uf) start(thmC|rand)"""
import sys, time, json, numpy as np
sys.path.insert(0, '../p357'); from mutlib import thmC, unit
N, seed, secs, obj, start = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5]
n = N - 1; k = (N - 2) // 2; rng = np.random.default_rng(seed)
I, J = np.array([(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1)]).T
free = (I >= 3) & (J <= n - 2) & (J - I >= 5)
def cross(g):
    a, b, c, d = g[I - 1], g[I], g[J - 1], g[J]
    D = lambda x, y, z: np.einsum('ij,ij->i', x, np.cross(y, z))
    s = np.stack([D(b, c, d), -D(a, c, d), D(a, b, d), -D(a, b, c)], 1)
    return (np.all(s > 0, 1) | np.all(s < 0, 1))
def score(g):
    c = cross(g); return (c[free].sum() if obj == 'Uf' else c.sum()), c.sum(), c[free].sum()
g = thmC(N + 1) if start == 'thmC' else unit(rng.normal(size=(N, 3)))
cur, U, Uf = score(g); best = (cur, U, Uf, g.copy()); t0 = time.time(); T = 1.0; it = 0
while time.time() - t0 < secs:
    it += 1; frac = (time.time() - t0) / secs; T = 1.5 * (1 - frac) + 0.05; sig = 0.3 * (1 - frac) + 0.02
    h = g.copy(); l = rng.integers(N); h[l] = unit(h[l] + sig * rng.normal(size=3))
    sc, U2, Uf2 = score(h)
    if sc >= cur or rng.random() < np.exp((sc - cur) / T):
        g, cur, U, Uf = h, sc, U2, Uf2
        if cur > best[0]: best = (cur, U, Uf, g.copy())
print(f'N {N} k {k} k^2 {k*k} obj {obj} start {start} seed {seed} iters {it}: best obj {best[0]} (U {best[1]}, U_free {best[2]}); '
      f'U - k^2 = {best[1] - k*k}; U_free - k^2 = {best[2] - k*k}')
json.dump(dict(N=N, U=int(best[1]), Uf=int(best[2]), g=best[3].tolist()), open(f'out/maxU_N{N}_{obj}_{start}_s{seed}.json', 'w'))
