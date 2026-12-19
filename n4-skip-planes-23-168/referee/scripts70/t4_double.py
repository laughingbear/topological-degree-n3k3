import sys, random
from dbl import *
rng = random.Random(int(sys.argv[1]))
print('n theta m V eps mode | x x2 b a0 halfsummin sigma | x2-b | pred x2=theta n^2/2, b=theta(1+theta)n^2/2')
for n in (9, 11, 13, 15, 17):
    for th in (0.1, 0.2, 0.3, 0.5, 1.0):
        m = max(1, round(th*n)); thr = m/n
        for eps in (1e-3, 3e-2):
            for mode in ('rand', 'next'):
                if n + m > 26: continue
                for tr in range(5):
                    P = doubled(n, m, rng, eps, mode)
                    try: R = lemmaS(P)
                    except Degenerate: continue
                    s = 1 if R['x'] >= 0 else -1
                    print(n, round(thr, 3), m, len(P), eps, mode, '|', R['x'], R['x2'], R['b'], R['a0'], R['halfsummin'], R['sigma'], '|', s*R['x2'] - R['b'], '|', round(thr*n*n/2, 1), round(thr*(1+thr)*n*n/2, 1), flush=True)
                    break
