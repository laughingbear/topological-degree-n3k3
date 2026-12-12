"""Parity tiling (P362 2): tiles {2s-1,2s} x {2t,2t+1} (t >= s+1; window tiles have the invalid pair... none: all 4 pairs valid when t >= s+1)
plus singletons (2s-1, 2s+1).  Nominal 2 per 4-tile, 1 per singleton; total k^2.  For each odd/even tail (all-good colouring, value U) and for
Z_k, list tiles whose crossing count differs from nominal (over = count > nominal, i.e. 3 or 4 crossings in a 4-tile; under = fewer)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p356'))
from fliplib import Setting
def tiles(k):
    T = []
    for s in range(1, k + 1):
        T.append((('S', s), [(2*s-1, 2*s+1)], 1))
        for t in range(s + 1, k + 1):
            T.append((('C', s, t), [(2*s-1, 2*t), (2*s-1, 2*t+1), (2*s, 2*t), (2*s, 2*t+1)], 2))
    return T
for N in (8, 10, 12, 14):
    S = Setting(N); k = S.k
    allp = {(i, j) for i in range(1, N) for j in range(i + 2, N)}
    assert sorted(p for _, q, _ in tiles(k) for p in q) == sorted(allp)
    for t in range(1, N, 2):
        order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1))
        cross = {S.H[F] for F in S.cyclic(order) if F in S.H}
        off = [(name, len([p for p in q if p in cross]), nom) for name, q, nom in tiles(k) if len([p for p in q if p in cross]) != nom]
        print(f'N {N} tail {t}: U {len(cross)} off-nominal tiles (tile, crossings, nominal): {off}')
