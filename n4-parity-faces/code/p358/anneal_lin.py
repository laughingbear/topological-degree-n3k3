"""P358: Metropolis walk over labelled spheres (bistellar flips + transpositions), score = Phi_lin (LP).  python3 anneal_lin.py N seed start secs [T0 T1]; env MODE=lin|hiU"""
import sys, os, json, time, random, math, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
from linlib import *
N, seed, start, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], float(sys.argv[4])
T0, T1 = (float(sys.argv[5]), float(sys.argv[6])) if len(sys.argv) > 6 else (1.5, 0.2)
S = Setting(N); k2 = S.k ** 2; rng = random.Random(seed); MODE = os.environ.get('MODE', 'lin')
def score(p, U): return p if MODE == 'lin' else p - 2 * max(0, k2 + 1 - U)
def rand_move(fac):
    if rng.random() < 0.3:
        a, b = rng.sample(range(N), 2); p = list(range(N)); p[a], p[b] = b, a; return S.relabel(fac, p)
    mv = S.moves(fac); rem, add = rng.choice(mv); return (fac - rem) | add
if start == 'simplex': fac = S.simplex(rng.sample(range(N), S.d + 2))
elif start == 'cyclicrand': fac = S.cyclic(rng.sample(range(N), N))
elif start.startswith('tail'):
    t = int(start[4:]); fac = S.cyclic(list(range(N - t)) + list(range(N - 1, N - t - 1, -1)))
elif start == 'scramble':
    fac = S.cyclic(rng.sample(range(N), N))
    for _ in range(200): fac = rand_move(fac)
A = S.analyse(fac); phi = score(phi_lin(A), A['U'])
tally = collections.Counter(); best = (-1, 0, None); viol = []; t0 = time.time(); steps = acc = 0
while time.time() - t0 < secs:
    T = T0 + (T1 - T0) * (time.time() - t0) / secs
    new = rand_move(fac); B = S.analyse(new); p2 = phi_lin(B); steps += 1
    tally[(B['U'], round(p2, 2))] += 1
    if p2 > k2 + 1e-6 or (B['U'] > k2 and p2 > k2 - 1 + 1e-6): viol.append((p2, B['U'], sorted(new)))
    if p2 > best[0] + 1e-9: best = (p2, B['U'], sorted(new))
    sc = score(p2, B['U'])
    if sc >= phi or rng.random() < math.exp((sc - phi) / T): fac, phi = new, sc; acc += 1
os.makedirs('out', exist_ok=True); tag = f'N{N}_{start}_{MODE}_s{seed}'
byU = {}
for (u, p), c in tally.items(): byU[u] = max(byU.get(u, -9), p)
json.dump(dict(mode=MODE, N=N, seed=seed, start=start, secs=secs, steps=steps, best=best, viol=viol[:50], nviol=len(viol),
               tally={f'{u},{p}': c for (u, p), c in sorted(tally.items())}), open(f'out/{tag}.json', 'w'))
print(tag, 'steps', steps, 'acc', acc, 'best (lin,U)', best[:2], 'viol', len(viol), 'max lin by U:', sorted(byU.items()), flush=True)
