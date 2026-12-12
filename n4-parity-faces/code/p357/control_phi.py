"""Control: mutlib.phi_lp (heights, B&B) == P353 test9.phi_lp (Gale facet normals, exhaustive by number of flips) on V = 9 paths,
random and random-walk (higher U), and on V = 7."""
import sys, os, time, collections, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
sys.path.insert(0, os.path.join(H, '..', 'p353')); sys.path.insert(0, os.path.join(H, '..', 'referee-batch4'))
import mutlib, galelib, test9
rng = np.random.default_rng(3571); t0 = time.time(); agree = n = 0; byU = collections.Counter(); bad = []
while time.time() - t0 < 60:
    g = test9.rand_path(rng, n % 3 != 0, step=[0.9, 0.6, 0.35][n % 3]); n += 1
    r = galelib.analyse(g); a = test9.phi_lp(r)[0] if r['cross'] else 0; b = mutlib.phi_lp(g)
    agree += a == b; byU[len(r['cross'])] += 1
    if a != b: bad.append((len(r['cross']), a, b))
print('V=9 paths', n, 'agree', agree, 'bad', bad[:5], 'U distribution', dict(sorted(byU.items())), round(time.time() - t0), 's')
