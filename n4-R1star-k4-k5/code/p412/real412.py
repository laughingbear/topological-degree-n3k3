"""P412 POST-HOC PH2 (prereg note 2, 14:43 PT): is a (V1)/(V2) violation realisable by heights?
usage (cwd math-lab/): python p412/real412.py TAG json index KEY seed nrestart      KEY = D1 or D2
 (a) LP (HiGHS, float): heights h with eta_S * (alpha_S . h) >= 1 on every positive 4-set, for the stored witness KEY_eta; a returned h is
     rounded to Fractions and the pattern is re-checked exactly.
 (b) search: maximise min_l D_l(h) (eta_S = sign(alpha_S . h) on all positive 4-sets) by random restarts + coordinate moves in floats;
     the best h is converted to Fractions and evaluated exactly (integers)."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core412 import *
from scipy.optimize import linprog
TAG, fn, q, KEY, seed, nres = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
LOGF = open('p412/out/real412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p412/real412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
d = json.load(open(fn))[q]; G = frG(d['g']); N = len(G); n = N - 1; pos, H, cycles = structure(G); full = list(range(N)); Ss = list(pos)
Ds = [lin(H, Hof(G, full[:l] + full[l + 1:], pos)) for l in range(N)] if KEY == 'D1' else [lin(H, Hof(G, full[:l] + full[l + 2:], pos)) for l in range(N - 1)]
bud = cn(n) if KEY == 'D1' else n - 2
A = np.zeros((len(Ss), N))
for r, S in enumerate(Ss):
    for l, c in zip(S, pos[S]): A[r, l] = float(c)
A /= np.abs(A).max(axis=1)[:, None]
C = np.array([[D.get(S, 0) for S in Ss] for D in Ds], dtype=float)
def exact(h):
    hf = [Fr(float(x)) for x in h]; eta = {}
    for S in Ss:
        v = sum(c * hf[l] for l, c in zip(S, pos[S])); assert v != 0; eta[S] = 1 if v > 0 else -1
    ok, vals = verify(cycles, Ds, eta); assert ok; return eta, vals
if KEY + '_eta' in d:
    eta0 = {tuple(map(int, s.split(','))): e for s, e in d[KEY + '_eta'].items()}; sg = np.array([eta0[S] for S in Ss], dtype=float)
    res = linprog(np.zeros(N), A_ub=-(A * sg[:, None]), b_ub=-np.ones(len(Ss)), bounds=[(None, None)] * N, method='highs')
    if res.status == 0:
        eta, vals = exact(res.x); log('(a) LP feasible; exact re-check: pattern equals the witness: %s; D = %s' % (eta == eta0, vals)); log('    h = %s' % [float(x).hex() for x in res.x])
    else: log('(a) LP status %d (%s): the stored witness eta is NOT a height pattern (float LP, not an exact certificate)' % (res.status, res.message))
rng = np.random.default_rng(seed); best = (-99, None); t0 = time.time(); hist = {}
def f(h): return (C @ np.sign(A @ h)).min()
for rs in range(nres):
    h = rng.normal(size=N); v = f(h); stall = 0
    while stall < 300:
        h2 = h.copy(); idx = rng.choice(N, size=rng.integers(1, 4), replace=False); h2[idx] += rng.normal(size=len(idx)) * rng.choice([0.03, 0.3, 1.5]); v2 = f(h2)
        if v2 >= v: stall = 0 if v2 > v else stall + 1; h, v = h2, v2
        else: stall += 1
    hist[int(v)] = hist.get(int(v), 0) + 1
    if v > best[0]: best = (v, h.copy())
eta, vals = exact(best[1])
log('(b) search: %d restarts, seed %d, %.0f s; local-max histogram of min_l D_l: %s; best h exact: D = %s, min %d vs budget %d -> %s; X(h) = %d'
    % (nres, seed, time.time() - t0, sorted(hist.items()), vals, min(vals), bud, 'REALISABLE VIOLATION' if min(vals) > bud else 'no realisable violation found',
       sum(io * eta[S] for S, io in H.items())))
log('    best h = %s' % [float(x).hex() for x in best[1]])
