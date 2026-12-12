"""Check of the hand description of the odd-tail types: points y_0..y_{N-1} in convex position (on a parabola), placed at positions order(t) (label l sits at position pos[l]),
g_l = (-1)^l (y_{pos[l]}, 1).  Compare the Gale complex with fliplib's cyclic(order(t)) (as labelled complexes) and count U; Phi_LP of this realisation."""
import sys, os, itertools, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
from linlib import *
import mutlib
for N in (6, 8, 10):
    S = Setting(N); k = S.k
    for t in range(1, N, 2):
        order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1))      # order[p] = label at position p
        pos = {lab: p for p, lab in enumerate(order)}
        xs = np.linspace(-1, 1, N); Y = np.stack([xs, xs ** 2, np.ones(N)], 1)
        g = np.array([(-1) ** l * Y[pos[l]] for l in range(N)])
        fac = set()
        for q in itertools.combinations(range(N), 4):
            a, b, c, d = g[list(q)]
            dep = np.array([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])]); s = np.sign(dep)
            if (s == s[0]).all(): fac.add(S.ALL ^ sum(1 << v for v in q))
        same = fac == S.cyclic(order); A = S.analyse(fac)
        vis = sorted(S.H[F] for F in A['iota'])
        print('N', N, 'tail', t, 'complex == cyclic(order):', same, 'U', A['U'], 'k^2', k * k, 'Phi_LP(this realisation)', mutlib.phi_lp(mutlib.unit(g)), flush=True)
