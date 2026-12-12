"""Realisability of the P356 odd-tail extremal labellings: path g'_{order(t)[l]} = g_l (Theorem C points relabelled), V = 7..13.
Report U, Phi_LP and whether the crossing set is the set of H-facets of the tail-t labelled C(N,N-4)."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..', 'p356'))
from mutlib import thmC, table, phi_lp
from fliplib import Setting
for V in (7, 9, 11, 13):
    N = V - 1; S = Setting(N); g = thmC(V); row = []
    for t in range(1, N + 1):
        order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1))
        g2 = np.zeros_like(g)
        for l in range(N): g2[order[l]] = g[l]
        cross = {p for p, *_ in table(g2)}
        Hset = {S.H[F] for F in S.cyclic(order) if F in S.H}
        row.append((t, len(cross), phi_lp(g2), cross == Hset))
    print('V', V, '(tail, U, Phi_LP, crossing set = tail H-facets):', row, flush=True)
