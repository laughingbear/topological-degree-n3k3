import sys, os, json, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p354'))
import f9lib
from loclib import *
N = 8; S = Setting(N); sph = f9lib.load_spheres()
rows = json.load(open(os.path.join(H_, '..', 'p354', 'runF9_U10.json')))['rows']
def name(F):
    c = [v for v in range(N) if not F >> v & 1]
    return ('H%d%d' % S.H[F]) if F in S.H else 'n' + ''.join(map(str, c))
cnt = collections.Counter(); shown = 0
for r in rows:
    nv, fac = sph[r['sphere']]; lab = r['labelling']
    A = S.analyse({sum(1 << lab[v] for v in F) for F in fac}); fl = A['facets']
    if r['U'] != 10 or phi_loc(S, A, None) < 9.5: continue
    cnt[r['sphere']] += 1
    if shown >= 2: continue
    shown += 1
    val, Q, mu = phi_lin(A, want_dual=True)
    print('sphere', r['sphere'], 'face', r['phi_face'], 'lin', val, 'crossing:', ' '.join('%d%d%s' % (S.H[F] + ('+' if s > 0 else '-',)) for F, s in sorted(A['iota'].items(), key=lambda x: S.H[x[0]])))
    for a in range(len(Q)):
        for sgn, m in ((1, mu[2 * a]), (-1, mu[2 * a + 1])):
            if m > 1e-9:
                q = Q[a]; E = fl[q[0]]
                for t in q: E &= fl[t]
                print('  mu=%.3f T=%s  ' % (m, ''.join(str(v) for v in range(N) if not E >> v & 1)), ' '.join(('+' if sgn * (-1) ** p > 0 else '-') + name(fl[t]) for p, t in enumerate(q)))
print(cnt)
