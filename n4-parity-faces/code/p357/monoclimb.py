"""Non-decreasing walk on Phi_face over real configurations: move one point by a small Gaussian step (crosses few mutations),
accept iff Phi_face does not drop (plateaus allowed).  Each climb: up to 1500 tries; report final Phi_face and whether it reached k^2.
Usage: monoclimb.py V seed seconds"""
import sys, os, json, time, itertools, collections, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..', 'p356'))
from mutlib import unit, table
from fliplib import Setting
V, seed, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); N = V - 1; FS = Setting(N); K2 = FS.k ** 2
rng = np.random.default_rng(seed)
def phi_face(g):
    fac = set()
    for S in itertools.combinations(range(N), 4):
        a, b, c, d = (g[x] for x in S)
        dep = np.sign([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        if (dep == dep[0]).all(): fac.add(FS.ALL ^ sum(1 << x for x in S))
    return FS.phi_face(FS.analyse(fac)) if fac else 0
t0 = time.time(); finals = []
while time.time() - t0 < secs:
    g = unit(rng.standard_normal((N, 3))); p = phi_face(g); start = p; tries = 0; last_up = 0
    while tries < 1500 and p < K2 and time.time() - t0 < secs:
        g2 = g.copy(); l = rng.integers(N); g2[l] = unit(g2[l] + rng.choice([0.05, 0.15, 0.4]) * rng.standard_normal(3)); tries += 1
        p2 = phi_face(g2)
        if p2 >= p:
            if p2 > p: last_up = tries
            g, p = g2, p2
    finals.append(dict(start=start, final=p, tries=tries, last_up=last_up, U=len(table(g)), g=g.tolist()))
c = collections.Counter(f['final'] for f in finals)
print(f'V{V} s{seed} climbs', len(finals), 'final Phi_face', dict(sorted(c.items())), 'reached k^2:', sum(f['final'] == K2 for f in finals),
      'median tries to finish', sorted(f['tries'] for f in finals)[len(finals) // 2], flush=True)
json.dump(finals, open(os.path.join(H, 'out', f'mono_V{V}_s{seed}.json'), 'w'))
