"""P411 convention check: sum over j of -Q_{N,before}(j, h) must equal X(h) (lib15) for every generic h.  usage: python p411/check411.py"""
import sys, random, json, importlib.util
from fractions import Fraction as Fr
sys.path.insert(0, 'p406/ref15/referee-batch15-2026-12-12/code'); import lib15
spec = importlib.util.spec_from_file_location('c', 'p411/circ411.py')
src = open('p411/circ411.py').read().split('import random\nout = {}')[0].replace("TAG = sys.argv[1]", "TAG = 'check'")
ns = {}; exec(compile(src, 'circ411_head', 'exec'), ns)
L = open('p411/out/check411.log', 'w')
def log(*a): s = ' '.join(str(x) for x in a); print(s); L.write(s + '\n')
log('# command: python p411/check411.py   (cwd work/)')
rng = random.Random(4111); bad = 0; tot = 0
paths = [('thmC_k%d' % k, ns['thmC_planar'](k)) for k in (3, 4, 5)]
S = json.load(open('p408/out/samples408_k4.json'))
paths += [('p408_k4_#%d' % n, [tuple(Fr(float.fromhex(z)) for z in r) for r in S[n]['g']]) for n in (7, 13, 47, 50)]
for name, G in paths:
    F = lib15.Flip(G); pcs = {j: ns['piercings'](G, j) for j in range(1, len(G))}
    for _ in range(50):
        h = [Fr(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6) for _ in range(len(G))]
        X, _ = lib15.X_of_h(F.P, h); s = 0
        for j, pc in pcs.items():
            for w, side, d, coef in pc:
                if w == 1 and side == 0:
                    val = sum(c * h[l] for l, c in coef.items()); s -= d * (1 if val > 0 else -1)
        tot += 1; bad += (s != X)
    log('%s: U %d; 50 random h: sum_j -Q_N_before == X(h) on all: %s' % (name, F.U, bad == 0))
log('total mismatches %d of %d' % (bad, tot))
