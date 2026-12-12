"""P358: walk as anneal_lin, score = restricted LP (cycles whose 6-set T has run-shape in FAM); also records full Phi_lin of best states.
python3 anneal_fam.py N seed start secs T0 T1 ; env MODE=lin|hiU, FAM='6,33' """
import sys, os, json, time, random, math, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
from linlib import *
N, seed, start, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], float(sys.argv[4])
T0, T1 = (float(sys.argv[5]), float(sys.argv[6])) if len(sys.argv) > 6 else (1.5, 0.2)
S = Setting(N); k2 = S.k ** 2; rng = random.Random(seed); MODE = os.environ.get('MODE', 'lin')
FAM = set(tuple(int(ch) for ch in w) for w in os.environ.get('FAM', '6,33').split(','))
def shape(Tc):
    runs = []; cur = 1
    for a, b in zip(Tc, Tc[1:]):
        if b == a + 1: cur += 1
        else: runs.append(cur); cur = 1
    runs.append(cur); return tuple(sorted(runs, reverse=True))
def restrict(A):
    fl = A['facets']; cyc = []
    for c in A['cycles']:
        E = fl[c[0]]
        for t in c: E &= fl[t]
        if shape([v for v in range(N) if not E >> v & 1]) in FAM: cyc.append(c)
    B = dict(A); B['cycles'] = cyc; return B
def score(p, U): return p if MODE == 'lin' else p - 2 * max(0, k2 + 1 - U)
def rand_move(fac):
    if rng.random() < 0.3:
        a, b = rng.sample(range(N), 2); p = list(range(N)); p[a], p[b] = b, a; return S.relabel(fac, p)
    mv = S.moves(fac); rem, add = rng.choice(mv); return (fac - rem) | add
if start == 'simplex': fac = S.simplex(rng.sample(range(N), S.d + 2))
elif start.startswith('tail'):
    t = int(start[4:]); fac = S.cyclic(list(range(N - t)) + list(range(N - 1, N - t - 1, -1)))
elif start == 'scramble':
    fac = S.cyclic(rng.sample(range(N), N))
    for _ in range(200): fac = rand_move(fac)
A = S.analyse(fac); phi = score(phi_lin(restrict(A)), A['U'])
byU = {}; viol = []; t0 = time.time(); steps = 0
while time.time() - t0 < secs:
    T = T0 + (T1 - T0) * (time.time() - t0) / secs
    new = rand_move(fac); B = S.analyse(new); p2 = phi_lin(restrict(B)); steps += 1
    byU[B['U']] = max(byU.get(B['U'], -9), round(p2, 2))
    if p2 > k2 + 1e-6 or (B['U'] > k2 and p2 > k2 - 1 + 1e-6): viol.append((p2, B['U'], sorted(new)))
    sc = score(p2, B['U'])
    if sc >= phi or rng.random() < math.exp((sc - phi) / T): fac, phi = new, sc
os.makedirs('out', exist_ok=True); tag = f'fam_N{N}_{start}_{MODE}_s{seed}'
json.dump(dict(fam=sorted(FAM), steps=steps, byU=sorted(byU.items()), nviol=len(viol), viol=viol[:30]), open(f'out/{tag}.json', 'w'))
print(tag, sorted(FAM), 'steps', steps, 'viol', len(viol), 'max by U:', sorted(byU.items()), flush=True)
