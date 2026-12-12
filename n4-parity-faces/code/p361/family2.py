"""Family Z(beta, gamma, r0, r1): y_l at angle -l*beta + gamma*[l odd], radius r0 (even l) / r1 (odd l); g_l = (-1)^l (y_l, 1)."""
import sys, numpy as np
from family import cross_count
def famZ(N, beta, gamma, r0, r1):
    l = np.arange(N); psi = -l * beta + gamma * (l % 2); r = np.where(l % 2 == 0, r0, r1)
    return np.stack([r * np.cos(psi), r * np.sin(psi), np.ones(N)], 1) * ((-1.0) ** l)[:, None]
if __name__ == '__main__':
    for N in (28, 40, 60):
        k = (N - 2) // 2; best = None
        for beta in np.linspace(0.01, 0.4, 40):
            for gamma in np.linspace(0, 1.2, 25):
                for (r0, r1) in ((1, 1), (1, 1.2), (1.2, 1), (1, 1.5), (1.5, 1), (1, 2), (2, 1)):
                    U, Uf, nf, m = cross_count(famZ(N, beta, gamma, r0, r1))
                    if best is None or Uf > best[1]: best = (U, Uf, nf, beta, gamma, r0, r1, m)
        print(f'N {N} k^2 {k*k} free {best[2]} valid pairs {k*(2*k-1)}: U {best[0]} U_free {best[1]} beta {best[3]:.3f} gamma {best[4]:.3f} r {best[5]},{best[6]} min|det| {best[7]:.1e}')
