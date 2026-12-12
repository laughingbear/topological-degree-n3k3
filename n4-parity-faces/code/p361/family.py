"""Explicit family: g_l = (-1)^l (cos(l*alpha), sin(l*alpha), h), i.e. alternating signs over points on a circle visited with step alpha."""
import sys, numpy as np
def cross_count(g):
    N = len(g); n = N - 1
    I, J = np.array([(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1)]).T
    a, b, c, d = g[I - 1], g[I], g[J - 1], g[J]
    D = lambda x, y, z: np.einsum('ij,ij->i', x, np.cross(y, z))
    s = np.stack([D(b, c, d), -D(a, c, d), D(a, b, d), -D(a, b, c)], 1)
    cr = (np.all(s > 0, 1) | np.all(s < 0, 1)); free = (I >= 3) & (J <= n - 2) & (J - I >= 5)
    return cr.sum(), cr[free].sum(), free.sum(), np.abs(s).min()
def fam(N, alpha, h):
    l = np.arange(N); g = np.stack([np.cos(l * alpha), np.sin(l * alpha), h * np.ones(N)], 1) * ((-1.0) ** l)[:, None]
    return g
if __name__ == '__main__':
    for N in (28, 40, 60):
        k = (N - 2) // 2; best = None
        for alpha in np.linspace(0.05, 3.0, 300):
            for h in (0.2, 0.5, 1.0, 2.0):
                U, Uf, nf, m = cross_count(fam(N, alpha, h))
                if best is None or Uf > best[1]: best = (U, Uf, nf, alpha, h, m)
        print(f'N {N} k^2 {k*k} free pairs {best[2]}: best U {best[0]} U_free {best[1]} at alpha {best[3]:.4f} h {best[4]}  (min |det| {best[5]:.2e})')
