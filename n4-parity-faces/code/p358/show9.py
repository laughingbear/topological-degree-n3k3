import sys, os, json, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from linlib import *
N = 8; S = Setting(N); sph = f9lib.load_spheres()
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
want = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
def name(F):
    c = [v for v in range(N) if not F >> v & 1]
    return ('H%d%d' % S.H[F]) if F in S.H else 'n' + ''.join(map(str, c))
seen = set()
for r in rows:
    key = (r['U'], r['phi_face'])
    if key not in want or key in seen: continue
    seen.add(key)
    nv, fac = sph[r['sphere']]; lab = r['labelling']
    A = S.analyse({sum(1 << lab[v] for v in F) for F in fac}); fl = A['facets']
    val, Q, mu = phi_lin(A, want_dual=True)
    print('=== U, face, lin', r['U'], r['phi_face'], round(val, 3), 'sphere', r['sphere'], 'facets', len(fl))
    print('crossing:', ' '.join('%d%d%s' % (S.H[F] + ('+' if s > 0 else '-',)) for F, s in sorted(A['iota'].items(), key=lambda x: S.H[x[0]])))
    cov = {}
    for a in range(len(Q)):
        for sgn, m in ((1, mu[2 * a]), (-1, mu[2 * a + 1])):
            if m > 1e-9:
                q = Q[a]; T = None
                E = fl[q[0]]
                for t in q: E &= fl[t]
                Tc = [v for v in range(N) if not E >> v & 1]
                print('  mu=%.3f T=%s  ' % (m, ''.join(map(str, Tc))), ' '.join(('+' if sgn * (-1) ** p > 0 else '-') + name(fl[t]) for p, t in enumerate(q)))
