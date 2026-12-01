# Real maps, exact integer arithmetic: Lemma F (sign of a covering slot), Lemma X, Theorem P.
import itertools, random, sys, time
from real import facets, det, degs, flip
def sparse_lists(V):
    out = {}
    for h in range(1, V // 2 + 1):
        out[h] = [U for U in itertools.combinations(range(V), h) if all((U[(i + 1) % h] - U[i]) % V >= 2 for i in range(h))] if h > 1 else [(v,) for v in range(V)]
    return out
EQ = {}
rng = random.Random(int(sys.argv[1])); T = float(sys.argv[2]); t0 = time.time()
nT = badT = eqT = nL = badL = eqL = nF = badF = maps = 0; SP = {V: sparse_lists(V) for V in range(7, 13)}
while time.time() - t0 < T:
    V = rng.randint(7, 12); F = facets(V)
    if rng.random() < 0.4: C = [[rng.randint(-30, 30) for _ in range(4)] for _ in range(V)]
    else:
        ts = sorted(rng.sample(range(-25, 26), V)); sg = [rng.choice((1, 1, -1)) for _ in range(V)]
        C = [[sg[i] * (-1) ** i * t ** k + (rng.randint(-1, 1) if k == 0 else 0) for k in range(4)] for i, t in enumerate(ts)]
    u = [rng.randint(-50, 50) for _ in range(4)]
    try:
        d0, w0 = degs(C, u, F); maps += 1
        # Lemma F on every vertex y and slot
        for y in range(V):
            a, q = (y - 1) % V, (y + 1) % V
            for i in range(2, V - 2):
                j, j1 = (y + i) % V, (y + i + 1) % V
                D = det([C[a], C[y], C[j], C[j1]]); tgt = [-c for c in C[q]]
                co = [det([tgt, C[y], C[j], C[j1]]) * D, det([C[a], C[y], tgt, C[j1]]) * D, det([C[a], C[y], C[j], tgt]) * D]
                if all(c > 0 for c in co):
                    nF += 1; s = 1 if D > 0 else -1
                    tj = det([C[a], C[y], C[j], C[q]]); tj1 = det([C[a], C[y], C[j1], C[q]])
                    if not (tj * s < 0 and tj1 * s > 0): badF += 1; print('LEMMA F FAILS', V, y, j)
        for rep in range(8):
            h = rng.randint(1, V // 2); U = rng.choice(SP[V][h]); d1, _ = degs(flip(C, U), u, F); nT += 1
            S = d0 - d1; bound = h * (V - 2 - h) // 2; eqT += abs(S) == bound; EQ[(V % 2, h)] = EQ.get((V % 2, h), 0) + (abs(S) == bound)
            if abs(S) > bound: badT += 1; print('THEOREM FAILS', V, U, S, bound, C)
            y = rng.randrange(V); k = rng.randint(1, (V - 2) // 2)
            cand = [X for X in SP[V][k] if not set(X) & {y, (y + 1) % V, (y - 1) % V}]
            if not cand: continue
            X = rng.choice(cand); _, w2 = degs(flip(C, X), u, F); nL += 1; v = abs(w0[y] + w2[y]) + len(X)
            eqL += v == V - 3
            if v > V - 3: badL += 1; print('LEMMA X FAILS', V, y, X, w0[y], w2[y], C)
    except ZeroDivisionError: continue
print(f'maps {maps} | Lemma F: {nF} covering slots, failures {badF} | Lemma X: {nL} tests, failures {badL}, equality {eqL} | Theorem P: {nT} tests, failures {badT}, equality {eqT}')
print('equality in Theorem P by (V mod 2, h):', sorted(EQ.items()))
