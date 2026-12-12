"""P359: the family LP on Gale polytopes of REAL paths: Metropolis over configurations (one point moved per step), score family value (hiU).
Usage: realfam.py V seed secs start family"""
import sys, os, json, time, math, itertools, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p359')); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
import famlib
from famlib import Setting, phi_fam, FAMS
from mutlib import unit, thmC
V, seed, secs, start, fname = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5]
N = V - 1; famlib.NN[0] = N; fam = FAMS[fname]; S = Setting(N); k2 = S.k ** 2; rng = np.random.default_rng(seed)
def val(g):
    fac = set()
    for Q in itertools.combinations(range(N), 4):
        a, b, c, d = (g[x] for x in Q)
        dep = np.sign([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        if (dep == dep[0]).all(): fac.add(S.ALL ^ sum(1 << x for x in Q))
    if not fac: return 0.0, 0
    A = S.analyse(fac); return round(phi_fam(S, A, fam), 6), A['U']
if start == 'swap':
    pp = [l + 1 if l % 2 == 0 else l - 1 for l in range(N)]; tt = np.array([pp[l] + 1.0 for l in range(N)])
    g = unit(np.stack([1 - tt**2, 2*tt, 1 + tt**2], 1) * ((-1.0) ** np.arange(N))[:, None])
else:
    g = thmC(V) if start == 'thmC' else unit(rng.standard_normal((N, 3)))
v, U = val(g); cur = v - 2 * max(0, k2 + 1 - U); byU = collections.defaultdict(float); over = 0; t0 = time.time(); n = 0
while time.time() - t0 < secs:
    T = 1.2 - (time.time() - t0) / secs
    g2 = g.copy(); l = rng.integers(N); g2[l] = unit(g2[l] + rng.choice([0.05, 0.2, 0.6]) * rng.standard_normal(3)); n += 1
    v, U = val(g2); byU[U] = max(byU[U], v); over += v > k2 + 1e-7
    s2 = v - 2 * max(0, k2 + 1 - U)
    if s2 >= cur or rng.random() < math.exp((s2 - cur) / max(T, 0.2)): g, cur = g2, s2
print(f'V{V} {start} s{seed} configs', n, 'values above k^2:', over, 'max by U (U >= k^2-2):', {u: byU[u] for u in sorted(byU) if u >= k2 - 2}, flush=True)
