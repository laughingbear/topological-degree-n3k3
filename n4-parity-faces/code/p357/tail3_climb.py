"""Within the tail-3 / tail-5 labelled C(10,6) type (crossing set fixed), climb Phi_LP by random perturbation of the points."""
import sys, os, time, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from mutlib import thmC, table, phi_lp, unit
V = 11; N = 10; g0 = thmC(V); rng = np.random.default_rng(int(sys.argv[2])); t = int(sys.argv[1])
order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1)); g = np.zeros_like(g0)
for l in range(N): g[order[l]] = g0[l]
cross0 = {p for p, *_ in table(g)}; best = phi_lp(g); hist = {}; t0 = time.time(); n = 0
while time.time() - t0 < 75:
    sc = rng.choice([0.02, 0.05, 0.1, 0.2]); g2 = unit(g + sc * rng.standard_normal(g.shape)); n += 1
    if {p for p, *_ in table(g2)} != cross0: continue
    v = phi_lp(g2); hist[v] = hist.get(v, 0) + 1
    if v >= best: g, best = g2, v
print('tail', t, 'tries', n, 'same-type states', sum(hist.values()), 'Phi_LP histogram', dict(sorted(hist.items())), 'best', best)
