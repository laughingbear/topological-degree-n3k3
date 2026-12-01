# sanity of my own implementation: vectorised tables vs scalar code vs raw Fraction code; (A1) for all orderings; test-vector degree
import random, sys, itertools
from core import *
rng = random.Random(101); n = 0; maxw = {}
for V in range(5, 13):
    for rep in range(6 if V < 11 else 3):
        m = gen(V, rng); T = Tab(m)
        assert T.a1_consistent(), 'A1 inconsistent'
        for _ in range(40):
            N = rng.randrange(1 << V); y = rng.randrange(V)
            assert T.W[y][N] == m.w(y, N) == raw_w(twist(m.C, N), y)
        while True:
            u = [rng.randint(-97, 97) for _ in range(4)]
            try: D = T.deg_table(u); break
            except ValueError: pass
        assert np.array_equal(T.S, D[0] - D), 'S != deg C - deg C^N'
        for _ in range(5):
            N = rng.randrange(1 << V); assert raw_deg(twist(m.C, N), u) == D[N]
        # (A1) with random orderings, scalar
        for _ in range(10):
            U = rng.sample(range(V), rng.randint(1, V)); N0 = rng.randrange(1 << V) & ~mask(U)
            assert m.S_order(U, N0) == T.S[N0 ^ mask(U)] - T.S[N0]
        n += 1; maxw[V] = max(maxw.get(V, 0), int(abs(T.W).max()))
print('maps', n, 'all consistent: vectorised = scalar = raw; (A1) holds for every ordering and every twist; S = deg C - deg C^(N) (test-vector degree)')
print('max |w_y| seen per V:', maxw, ' (b = floor((V-3)/2))')
