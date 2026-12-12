"""P360: collect labelled spheres (flip walk) or real paths with U > k^2, walking on the F* LP value (hiU score as in P359).
Saves distinct states with U >= k^2 + 1 (facet bitmasks; for real paths also the coordinates).  Usage: gen_states.py N seed secs start kind
kind = flip | real"""
import sys, os, json, time, random, math, itertools, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p359')); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
import famlib
from famlib import Setting, phi_fam, FAMS
from mutlib import unit, thmC
N, seed, secs, start, kind = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5]
famlib.NN[0] = N; fam = FAMS['W4 + B4 end gap>=5']; S = Setting(N); k2 = S.k ** 2; rng = random.Random(seed); nrng = np.random.default_rng(seed)
def sc(v, U): return v - 2 * max(0, k2 + 1 - U)
def gale_fac(g):
    fac = set()
    for Q in itertools.combinations(range(N), 4):
        a, b, c, d = (g[x] for x in Q)
        dep = np.sign([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        if (dep == dep[0]).all(): fac.add(S.ALL ^ sum(1 << x for x in Q))
    return fac
if kind == 'flip':
    def mv(st):
        if rng.random() < 0.3:
            a, b = rng.sample(range(N), 2); p = list(range(N)); p[a], p[b] = b, a; return S.relabel(st, p)
        rem, add = rng.choice(S.moves(st)); return (st - rem) | add
    if start.startswith('tail'):
        t = int(start[4:]); st = S.cyclic(list(range(N - t)) + list(range(N - 1, N - t - 1, -1)))
    else:
        st = S.cyclic(rng.sample(range(N), N))
        for _ in range(200): st = mv(st)
    fac_of = lambda s: s
else:
    def mv(g):
        g2 = g.copy(); l = nrng.integers(N); g2[l] = unit(g2[l] + nrng.choice([0.05, 0.2, 0.6]) * nrng.standard_normal(3)); return g2
    st = thmC(N + 1) if start == 'thmC' else unit(nrng.standard_normal((N, 3)))
    fac_of = gale_fac
def evaluate(s):
    fac = fac_of(s)
    if not fac: return 0.0, 0, fac
    A = S.analyse(fac); return round(phi_fam(S, A, fam), 6), A['U'], fac
v, U, fac = evaluate(st); cur = sc(v, U); saved = {}; t0 = time.time(); steps = 0
while time.time() - t0 < secs:
    T = 1.2 - (time.time() - t0) / secs
    s2 = mv(st); v, U, fac = evaluate(s2); steps += 1
    if U > k2:
        key = tuple(sorted(fac))
        if key not in saved: saved[key] = dict(facets=list(key), U=U, val=v, g=(s2.tolist() if kind == 'real' else None))
    x = sc(v, U)
    if x >= cur or rng.random() < math.exp((x - cur) / max(T, 0.2)): st, cur = s2, x
json.dump(list(saved.values()), open(os.path.join(H_, 'out', f'states_N{N}_{kind}_{start}_s{seed}.json'), 'w'))
print(f'N{N} {kind} {start} s{seed} steps {steps} saved {len(saved)} max val {max([d["val"] for d in saved.values()] or [0])}', flush=True)
