# exact real-map checks: (1) one-fan bound |w_y(C)+w_y(C^(X))| <= beta(y,X) for EVERY X not containing y (neighbours allowed)
# (2) Theorem P': 2|S(U)| <= sum_y beta(y, U-y) for every U;  (3) adjacent pairs at odd V: |S| <= 2b-2;  at even V <= 2b-1
import itertools, random, sys, time
from real import facets, degs, flip
from model import beta
from functools import lru_cache
rng = random.Random(int(sys.argv[1])); T = float(sys.argv[2]); t0 = time.time(); n = dict(maps=0, X=0, Xeq=0, U=0, Ueq=0, adj=0, adjeq=0); bad = 0
@lru_cache(None)
def bt(V, X): return beta(V, set(X))
while time.time() - t0 < T:
    V = rng.randint(6, 10); F = facets(V); b = (V - 3) // 2
    if rng.random() < 0.4: C = [[rng.randint(-30, 30) for _ in range(4)] for _ in range(V)]
    else:
        ts = sorted(rng.sample(range(-25, 26), V)); sg = [rng.choice((1, 1, -1)) for _ in range(V)]
        C = [[sg[i] * (-1) ** i * t ** k + (rng.randint(-1, 1) if k == 0 else 0) for k in range(4)] for i, t in enumerate(ts)]
    u = [rng.randint(-50, 50) for _ in range(4)]
    try:
        tab = {}
        for r in range(V + 1):
            for N in itertools.combinations(range(V), r): tab[N] = degs(flip(C, N), u, F)
    except ZeroDivisionError: continue
    n['maps'] += 1; d0, w0 = tab[()]
    for y in range(V):
        others = [k for k in range(V) if k != y]
        for r in range(1, V):
            for X in itertools.combinations(others, r):
                B = bt(V, tuple(sorted((x - y) % V for x in X))); v = abs(w0[y] + tab[X][1][y]); n['X'] += 1; n['Xeq'] += v == B
                if v > B: bad += 1; print('ONE-FAN BOUND FAILS', V, y, X, v, B, C)
    for r in range(1, V):
        for U in itertools.combinations(range(V), r):
            G2 = sum(bt(V, tuple(sorted((x - y) % V for x in U if x != y))) for y in U); S = d0 - tab[U][0]; n['U'] += 1; n['Ueq'] += abs(S) == G2 // 2
            if 2 * abs(S) > G2: bad += 1; print('THEOREM FAILS', V, U, S, G2, C)
    for y in range(V):
        U = tuple(sorted((y, (y + 1) % V))); S = abs(d0 - tab[U][0]); lim = 2 * b - 2 if V % 2 else 2 * b - 1; n['adj'] += 1; n['adjeq'] += S == lim
        if S > lim: bad += 1; print('ADJACENT PAIR FAILS', V, U, S, lim, C)
print(n, 'failures', bad)
