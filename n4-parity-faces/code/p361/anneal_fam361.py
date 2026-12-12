"""P359 adversarial walk: maximise a family LP value over labelled spheres (P356 flip moves + label transpositions), score
value - 2*max(0, k^2+1-U) (hiU) so the walk lives at U > k^2.  Records max value by U and saves states exceeding k^2 - 1 at U > k^2
or exceeding k^2.  Usage: anneal_fam.py N seed secs start family_name"""
import sys, os, json, time, random, math, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p359'))
import famlib
from famlib import Setting, phi_fam, FAMS
N, seed, secs, start, fname = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5]
famlib.NN[0] = N; fam = FAMS[fname]; S = Setting(N); k2 = S.k ** 2; rng = random.Random(seed)
def sc(v, U): return v - 2 * max(0, k2 + 1 - U)
def mv(fac):
    if rng.random() < 0.3:
        a, b = rng.sample(range(N), 2); p = list(range(N)); p[a], p[b] = b, a; return S.relabel(fac, p)
    rem, add = rng.choice(S.moves(fac)); return (fac - rem) | add
if start == 'swap':
    o = []
    for m in range(N // 2): o += [2 * m + 1, 2 * m]
    fac = S.cyclic(o)
elif start.startswith('tail'):
    t = int(start[4:]); fac = S.cyclic(list(range(N - t)) + list(range(N - 1, N - t - 1, -1)))
else:
    fac = S.cyclic(rng.sample(range(N), N))
    for _ in range(200): fac = mv(fac)
A = S.analyse(fac); cur = sc(phi_fam(S, A, fam), A['U'])
byU = collections.defaultdict(float); bad = {}; t0 = time.time(); steps = 0
while time.time() - t0 < secs:
    T = 1.2 + (0.2 - 1.2) * (time.time() - t0) / secs
    new = mv(fac); B = S.analyse(new); v = round(phi_fam(S, B, fam), 6); steps += 1
    byU[B['U']] = max(byU[B['U']], v)
    if v > k2 + 1e-7 or (B['U'] > k2 and v > k2 - 1 + 1e-7): bad.setdefault(tuple(sorted(new)), (v, B['U']))
    s2 = sc(v, B['U'])
    if s2 >= cur or rng.random() < math.exp((s2 - cur) / T): fac, cur = new, s2
tag = f"N{N}_{fname.replace(' ', '').replace('+', '_').replace('>=', 'ge')}_{start}_s{seed}"
json.dump(dict(family=fname, N=N, seed=seed, start=start, steps=steps, byU=dict(byU), bad=[[list(k), v] for k, v in bad.items()]),
          open(os.path.join(H_, 'out', tag + '.json'), 'w'))
print(tag, 'steps', steps, 'max by U (U>=14):', {u: byU[u] for u in sorted(byU) if u >= 14}, 'violations:', len(bad), flush=True)
