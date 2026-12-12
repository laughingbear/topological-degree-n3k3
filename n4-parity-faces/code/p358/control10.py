"""Control: on random flip-walk states at N = 8, 10: Phi_face (MILP, fliplib) <= Phi_lin (all cycles) <= Phi_tri (6-windows + 3+3 blocks)."""
import sys, os, random, time, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
from loclib import *
for N, steps in ((8, 400), (10, 250)):
    S = Setting(N); rng = random.Random(5); FAM = {(6,), (3, 3)}; t0 = time.time()
    def restrict(A):
        fl = A['facets']; cyc = []
        for c in A['cycles']:
            E = fl[c[0]]
            for t in c: E &= fl[t]
            if shape([v for v in range(N) if not E >> v & 1]) in FAM: cyc.append(c)
        B = dict(A); B['cycles'] = cyc; return B
    fac = S.cyclic(rng.sample(range(N), N)); bad = 0; gap = collections.Counter()
    for s in range(steps):
        for _ in range(3):
            if rng.random() < 0.3:
                a, b = rng.sample(range(N), 2); p = list(range(N)); p[a], p[b] = b, a; fac = S.relabel(fac, p)
            else:
                rem, add = rng.choice(S.moves(fac)); fac = (fac - rem) | add
        A = S.analyse(fac); f = S.phi_face(A); l = phi_lin(A); t = phi_lin(restrict(A))
        bad += (f > l + 1e-7) or (l > t + 1e-7); gap[(round(l - f, 2), round(t - l, 2))] += 1
    print('N', N, 'states', steps, 'order violations', bad, '(lin-face, tri-lin) histogram', sorted(gap.items()), round(time.time() - t0, 1), 's', flush=True)
