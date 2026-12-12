"""Control 1b: mutlib.phi_lp == P353 test9.phi_lp on the stored P353 climbed paths (neq lists) and on states of a U-climb (V = 9)."""
import sys, os, json, glob, time, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
sys.path.insert(0, os.path.join(H, '..', 'p353')); sys.path.insert(0, os.path.join(H, '..', 'referee-batch4'))
import mutlib, galelib, test9
t0 = time.time(); res = []
for f in glob.glob(os.path.join(H, '..', 'p353', 'climb9b_s36*.json')):
    for e in json.load(open(f))['neq']:
        g = np.array(e['g']); r = galelib.analyse(g); res.append((len(r['cross']), test9.phi_lp(r)[0], mutlib.phi_lp(g)))
print('stored neq paths', len(res), 'agree', sum(a == b for _, a, b in res), 'U range', min(u for u, _, _ in res), max(u for u, _, _ in res))
rng = np.random.default_rng(3572); res2 = []
while time.time() - t0 < 150:
    g = mutlib.unit(rng.standard_normal((8, 3))); U = len(mutlib.table(g))
    for _ in range(300):
        g2 = mutlib.unit(g + 0.15 * rng.standard_normal((8, 3))); U2 = len(mutlib.table(g2))
        if U2 >= U:
            g, U = g2, U2
            if U >= 7:
                r = galelib.analyse(g); res2.append((U, test9.phi_lp(r)[0], mutlib.phi_lp(g)))
print('climb states U>=7', len(res2), 'agree', sum(a == b for _, a, b in res2), 'U max', max(u for u, _, _ in res2),
      'Phi max', max(b for *_, b in res2), round(time.time() - t0), 's')
