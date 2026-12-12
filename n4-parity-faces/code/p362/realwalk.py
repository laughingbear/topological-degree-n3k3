"""P362 adversarial walk on real paths: Metropolis on the F5 (or F*) LP value built from the path directly, hiU score
v - 2*max(0, k^2+1-U); one point moved per step.  Starts: zk, thmC, tail<t> (P358 5.2 convex alternating realisation), random.
Saves every configuration with value > k^2 (violation) and the best one.  Usage: realwalk.py V seed secs start [mode]"""
import sys, os, json, time, math, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
import f5lib
from mutlib import unit, thmC
V, seed, secs, start = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]; mode = sys.argv[5] if len(sys.argv) > 5 else 'F5'
N = V - 1; k = (N - 2) // 2; k2 = k * k; rng = np.random.default_rng(seed)
def tailpath(t):
    order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1)); pos = {l: p for p, l in enumerate(order)}
    th = 2 * np.pi * np.arange(N) / N
    return np.array([(-1) ** l * np.array([np.cos(th[pos[l]]), np.sin(th[pos[l]]), 1.0]) for l in range(N)])
if start == 'zk': g = unit(f5lib.zk(N))
elif start == 'thmC': g = thmC(V)
elif start.startswith('tail'): g = unit(tailpath(int(start[4:])))
else: g = unit(rng.standard_normal((N, 3)))
def ev(g):
    v, D = f5lib.phi(g, mode, want_dual=True); return round(v, 6), D['U']
v, U = ev(g); cur = v - 2 * max(0, k2 + 1 - U); byU = collections.defaultdict(float); viol = []; best = (v, U, g.tolist()); t0 = time.time(); n = 0
while time.time() - t0 < secs:
    T = 1.5 - 1.3 * (time.time() - t0) / secs
    g2 = g.copy(); l = rng.integers(N); g2[l] = unit(g2[l] + rng.choice([0.03, 0.1, 0.3, 0.8]) * rng.standard_normal(3)); n += 1
    v, U = ev(g2); byU[U] = max(byU[U], v)
    if v > k2 + 1e-7: viol.append(dict(v=v, U=U, g=g2.tolist()))
    if v > best[0]: best = (v, U, g2.tolist())
    s2 = v - 2 * max(0, k2 + 1 - U)
    if s2 >= cur or rng.random() < math.exp((s2 - cur) / max(T, 0.2)): g, cur = g2, s2
json.dump(dict(V=V, seed=seed, start=start, mode=mode, n=n, byU=dict(byU), best=best, viol=viol[:50], nviol=len(viol)), open(os.path.join(H_, 'out', f'walk_V{V}_{mode}_{start}_s{seed}.json'), 'w'))
top = sorted(byU.items(), key=lambda x: -x[1])[:3]
print(f'V{V} {mode} {start} s{seed}: configs {n}, max value {max(byU.values()):.3f} (k^2 = {k2}), violations {len(viol)}, top (U, value): {[(u, round(x, 2)) for u, x in top]}', flush=True)
