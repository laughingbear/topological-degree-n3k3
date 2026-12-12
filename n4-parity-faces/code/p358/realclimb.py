"""P358: real path configurations g in (S^2)^N; Gale complex = complements of positively dependent 4-sets; Metropolis on the restricted LP (6-windows + 3+3 blocks).
python3 realclimb.py N seed secs start(rand|thmC|tail<t>) [T0 T1]; env MODE=lin|hiU"""
import sys, os, json, time, math, itertools, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
from loclib import *
import mutlib
N, seed, secs, start = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
T0, T1 = (float(sys.argv[5]), float(sys.argv[6])) if len(sys.argv) > 6 else (1.0, 0.15)
S = Setting(N); k2 = S.k ** 2; rng = np.random.default_rng(seed); MODE = os.environ.get('MODE', 'hiU'); FAM = {(6,), (3, 3)}
C4 = list(itertools.combinations(range(N), 4))
def complex_of(g):
    fac = set()
    for q in C4:
        a, b, c, d = g[list(q)]
        dep = np.array([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        s = np.sign(dep)
        if (s == s[0]).all(): fac.add(S.ALL ^ sum(1 << v for v in q))
    return fac
def restrict(A):
    fl = A['facets']; cyc = []
    for c in A['cycles']:
        E = fl[c[0]]
        for t in c: E &= fl[t]
        if shape([v for v in range(N) if not E >> v & 1]) in FAM: cyc.append(c)
    B = dict(A); B['cycles'] = cyc; return B
def evaluate(g):
    fac = complex_of(g)
    if not fac: return 0.0, 0, fac
    A = S.analyse(fac); return phi_lin(restrict(A)), A['U'], fac
def score(p, U): return p if MODE == 'lin' else p - 2 * max(0, k2 + 1 - U)
V = N + 1
if start == 'rand': g = mutlib.unit(rng.standard_normal((N, 3)))
else:
    g = mutlib.thmC(V)
    if start.startswith('tail'):
        t = int(start[4:]); order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1)); g = g[order]
p, U, fac = evaluate(g); cur = score(p, U); byU = {}; viol = []; steps = 0; t0 = time.time()
while time.time() - t0 < secs:
    T = T0 + (T1 - T0) * (time.time() - t0) / secs
    g2 = g.copy(); m = rng.integers(1, 3); idx = rng.choice(N, m, replace=False); g2[idx] = mutlib.unit(g2[idx] + rng.standard_normal((m, 3)) * rng.choice([0.05, 0.2, 0.6]))
    p2, U2, fac2 = evaluate(g2); steps += 1
    byU[U2] = max(byU.get(U2, -9), round(p2, 2))
    if p2 > k2 + 1e-6 or (U2 > k2 and p2 > k2 - 1 + 1e-6): viol.append((p2, U2, g2.tolist()))
    sc = score(p2, U2)
    if sc >= cur or rng.random() < math.exp((sc - cur) / T): g, cur = g2, sc
os.makedirs('out', exist_ok=True); tag = f'real_N{N}_{start}_{MODE}_s{seed}'
json.dump(dict(steps=steps, byU=sorted(byU.items()), nviol=len(viol), viol=viol[:20]), open(f'out/{tag}.json', 'w'))
print(tag, 'steps', steps, 'viol', len(viol), 'max by U:', sorted(byU.items()), flush=True)
