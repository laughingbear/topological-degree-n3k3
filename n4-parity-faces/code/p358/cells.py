"""P358: cell accounting.  Arcs 1..n (n = N-1 = 2k+1), phantom arcs 0 and n+1.  Cell (a,b), 0 <= a < b <= n: the valid pairs among (a,b),(a,b+1),(a+1,b),(a+1,b+1)
(valid: 1 <= i, i+2 <= j <= n).  Every valid pair lies in exactly 4 cells, so 4 Phi = sum of cell sums.  Nominal value: 2 if the cell has >= 3 valid pairs, 1 if it has 1 or 2.
Sum of nominal values = 4 k^2.  Excess cells: sigma > nominal.  Real paths, x = iota*eta from an optimal (Phi_LP) height pattern.
python3 cells.py V seed nsamples mode(rand|climb)"""
import sys, os, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
import mutlib
V, seed, ns, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
N = V - 1; n = N - 1; k = (N - 2) // 2; rng = np.random.default_rng(seed)
def valid(i, j): return 1 <= i and i + 2 <= j <= n
CELLS = [(a, b) for a in range(0, n + 1) for b in range(a + 1, n + 1)]
def cell_pairs(a, b): return [p for p in ((a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)) if valid(*p)]
NOM = {c: (2 if len(cell_pairs(*c)) >= 3 else (1 if cell_pairs(*c) else 0)) for c in CELLS}
assert sum(NOM.values()) == 4 * k * k, sum(NOM.values())
def account(g):
    phi, pat = mutlib.phi_lp(g, return_pattern=True); T = mutlib.table(g)
    x = {t[0]: t[3] * pat[r] for r, t in enumerate(T)}
    assert sum(x.values()) == phi
    ex = []; de = []; 
    for c in CELLS:
        s = sum(x.get(p, 0) for p in cell_pairs(*c))
        if s > NOM[c]: ex.append((c, s - NOM[c]))
        elif s < NOM[c]: de.append((c, NOM[c] - s))
    assert 4 * phi == 4 * k * k + sum(e for _, e in ex) - sum(d for _, d in de)
    dist = []
    for (a, b), _ in ex: dist.append(min(max(abs(a - a2), abs(b - b2)) for (a2, b2), _ in de) if de else 99)
    return phi, len(T), ex, de, dist
hist = collections.Counter(); dh = collections.Counter(); maxE = 0; exkinds = collections.Counter()
for s in range(ns):
    g = mutlib.unit(rng.standard_normal((N, 3)))
    if mode == 'climb':
        best = len(mutlib.table(g))
        for _ in range(300):
            g2 = g.copy(); i = rng.integers(N); g2[i] = mutlib.unit(g2[i] + 0.3 * rng.standard_normal(3)); u2 = len(mutlib.table(g2))
            if u2 >= best: g, best = g2, u2
    phi, U, ex, de, dist = account(g)
    E = sum(e for _, e in ex); D = sum(d for _, d in de); hist[(U, phi, E, D)] += 1; maxE = max(maxE, E)
    for d in dist: dh[d] += 1
    for (a, b), e in ex: exkinds[('boundary' if a == 0 or b == n else 'interior', e)] += 1
print('V', V, mode, 'samples', ns, 'max E', maxE, 'excess kinds', dict(exkinds), 'distance excess->nearest deficit', sorted(dh.items()))
top = sorted(hist.items(), key=lambda kv: -kv[0][2])[:12]
print('(U, Phi, E, D) with largest E:', top)
