# test (4): sigma, m_par, b - m_par - sigma near records (|x| >= 0.95 x_rec), random perturbations at several scales
import sys, random
from r70 import *
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
for V in (10, 11, 12, 13, 14, 15, 16, 17):
    base = rec(V, rng) if V % 2 else screw(V, V//2 - 1, V//2 - 2, rng)
    x0 = abs(X(base)); stats = []; kept = 0
    for i in range(N):
        sc = rng.choice([S//100, S//30, S//10, S//5])
        P = [tuple(t + rng.randint(-sc, sc) for t in p) for p in base]
        try: R = lemmaS(P)
        except Degenerate: continue
        if abs(R['x']) < 0.95 * x0: continue
        kept += 1; s = 1 if R['x'] > 0 else -1
        m = R['mpar'] if V % 2 == 0 else R['msum'] / 2
        stats.append((s*R['sigma'], s*m, R['b'] - s*m - s*R['sigma'], R['b']))
    if stats:
        print(f'V={V} x_rec={x0} kept {kept}/{N}: sigma range [{min(t[0] for t in stats)}, {max(t[0] for t in stats)}], m range [{min(t[1] for t in stats)}, {max(t[1] for t in stats)}], '
              f'b range [{min(t[3] for t in stats)}, {max(t[3] for t in stats)}], min(b - m - sigma) = {min(t[2] for t in stats)}', flush=True)
