"""P364 adversarial walk (copy of p362/realwalk.py, family switch): Metropolis on the LP value of family MODE (F5 or par),
score v - 2*max(0, k^2+1-U); one point moved per step.  Keeps every configuration with value > k^2 (violation) and a sample of
'tight' configurations (U > k^2 and value >= k^2 - 2) for later tile analysis.
mode cleanpar = the clean-packing cost in the parity family (an upper bound for the parity LP).
Usage: walk364.py V seed secs start mode outdir"""
import sys, os, json, time, math, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
import lib364
from mutlib import unit, thmC
V, seed, secs, start, mode, outdir = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
N = V - 1; k = (N - 2) // 2; k2 = k * k; rng = np.random.default_rng(seed)
def tailpath(t):
    order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1)); pos = {l: p for p, l in enumerate(order)}
    th = 2 * np.pi * np.arange(N) / N
    return np.array([(-1) ** l * np.array([np.cos(th[pos[l]]), np.sin(th[pos[l]]), 1.0]) for l in range(N)])
if start == 'zk': g = unit(lib364.zk(N))
elif start == 'thmC': g = thmC(V)
elif start.startswith('tail'): g = unit(tailpath(int(start[4:])))
else: g = unit(rng.standard_normal((N, 3)))
def ev(g):
    if mode == 'cleanpar':
        import clean364; pr = lib364.setup(g, 'par')[0]; return clean364.clean(g, 'par'), len(pr)
    s = lib364.solve(g, mode); return round(s['val'], 6), s['U']
v, U = ev(g); cur = v - 2 * max(0, k2 + 1 - U); byU = collections.defaultdict(float); viol = []; tight = []; t0 = time.time(); n = 0
while time.time() - t0 < secs:
    T = 1.5 - 1.3 * (time.time() - t0) / secs
    g2 = g.copy(); l = rng.integers(N); g2[l] = unit(g2[l] + rng.choice([0.03, 0.1, 0.3, 0.8]) * rng.standard_normal(3)); n += 1
    v, U = ev(g2); byU[U] = max(byU[U], v)
    if v > k2 + 1e-7: viol.append(dict(v=v, U=U, g=g2.tolist()))
    if U > k2 and v >= k2 - 2 - 1e-7 and len(tight) < 400: tight.append(dict(v=v, U=U, g=g2.tolist()))
    s2 = v - 2 * max(0, k2 + 1 - U)
    if s2 >= cur or rng.random() < math.exp((s2 - cur) / max(T, 0.2)): g, cur = g2, s2
os.makedirs(outdir, exist_ok=True)
json.dump(dict(V=V, seed=seed, start=start, mode=mode, n=n, byU=dict(byU), viol=viol[:50], nviol=len(viol), tight=tight),
          open(os.path.join(outdir, f'walk_V{V}_{mode}_{start}_s{seed}.json'), 'w'))
hi = {u: x for u, x in byU.items() if u > k2}
print(f'V{V} {mode} {start} s{seed}: configs {n}, max {max(byU.values()):.3f} (k^2 = {k2}), max at U>k^2: {max(hi.values()) if hi else None}, violations {len(viol)}, tight kept {len(tight)}', flush=True)
