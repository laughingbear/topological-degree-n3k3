# usage: python3 climb.py MODE SEED SECONDS_PER_TASK VMIN VMAX
# Hill-climbing attacks (exact arithmetic).  MODE:
#   P      for each (V,h): maximise max_{sparse U, |U|=h} |deg C - deg C^(U)|          (Theorem P: <= h(V-2-h)/2)
#   X      for each (V,k): maximise max_{y, sparse X, |X|=k} |w_y(C)+w_y(C^(X))|       (Lemma X: <= V-3-k)
#   XB     for each V: maximise max_{y, non-sparse X} |w_y(C)+w_y(C^(X))| + blocks(X)   (section 6 lead: <= V-3)
#   HS     for each (V, sparse U): maximise |deg C| over maps having U as a half-space set (Corollary)
#   DEG    for each V: maximise |deg C|; then list sizes of half-space sets of the best map (depth law (H) as stated)
import sys, time, random
from topdeg import *
mode = sys.argv[1]; rng = random.Random(int(sys.argv[2])); TT = float(sys.argv[3]); VMIN, VMAX = int(sys.argv[4]), int(sys.argv[5])

def mutate(C, rng, keep_sign=None):
    C = [r[:] for r in C]; V = len(C); i = rng.randrange(V); sc = max(2, max(abs(a) for a in C[i])); r = rng.random()
    if r < .4:
        k = rng.randrange(4); C[i][k] += rng.randint(-max(1, sc // 4), max(1, sc // 4))
    elif r < .6:
        C[i] = [rng.randint(-sc, sc) for _ in range(4)]
    elif r < .85:
        a, b = rng.sample(range(V), 2); p, q = rng.choice((1, -1, 2, -2)), rng.choice((1, -1, 2, -2))
        C[i] = [p * x + q * y + rng.randint(-1, 1) for x, y in zip(C[a], C[b])]
    else:
        C[i] = [-a for a in C[i]]
    if keep_sign is not None:        # keep sign of first coordinate: + on U, - elsewhere (U stays a half-space set)
        want = 1 if keep_sign >> i & 1 else -1
        if C[i][0] * want <= 0: C[i][0] = want * (abs(C[i][0]) + 1)
    return C

def climb(V, score, T, keep_sign=None, target=None):
    best = (-10**9,); bestC = None; t0 = time.time(); F = facets(V)
    while time.time() - t0 < T:
        C = gen(V, rng)
        if keep_sign is not None:
            for i in range(V):
                want = 1 if keep_sign >> i & 1 else -1
                if C[i][0] * want <= 0: C[i][0] = want * (abs(C[i][0]) + 1)
        try: cur = score(Map(C, rand_u(rng), F))
        except Degenerate: continue
        stall = 0
        while stall < 400 and time.time() - t0 < T:
            C2 = mutate(C, rng, keep_sign)
            try: s2 = score(Map(C2, rand_u(rng), F))
            except Degenerate: continue
            if s2 >= cur:
                stall = 0 if s2 > cur else stall + 1; C, cur = C2, s2
            else: stall += 1
        if cur > best: best, bestC = cur, C
        if target is not None and best[0] > target: break
    return best, bestC

SPc = {}
def sparse_h(V, h):
    if V not in SPc: SPc[V] = sparse_cyclic(V)
    return [U for U in SPc[V] if bin(U).count('1') == h]

for V in range(VMIN, VMAX + 1):
    b = (V - 3) // 2
    if mode == 'P':
        for h in range(1, V // 2 + 1):
            Us = sparse_h(V, h); bound = h * (V - 2 - h) // 2
            def score(M):
                d0 = M.deg(); vals = [abs(d0 - M.deg(U)) for U in Us]; return (max(vals), sum(vals))
            best, C = climb(V, score, TT, target=bound)
            print(f'P V={V} h={h}: best max|S(U)| = {best[0]}  bound = {bound}  {"VIOLATION " + str(C) if best[0] > bound else "attained" if best[0] == bound else "not attained"}', flush=True)
            if best[0] == bound and h == V // 2 or best[0] > bound: print('   map:', C)
    elif mode == 'X':
        PSy = [path_subsets(V, y) for y in range(V)]
        for k in range(1, (V - 2) // 2 + 1):
            lst = [(y, X) for y in range(V) for X, kk, bl, sp in PSy[y] if sp and kk == k]
            if not lst: continue
            def score(M):
                vals = [abs(M.w(1 << y) + M.w(1 << y, X)) for y, X in lst]; return (max(vals), sum(vals))
            best, C = climb(V, score, TT, target=V - 3 - k)
            print(f'X V={V} |X|={k}: best max|w+w^X| = {best[0]}  bound = {V-3-k}  {"VIOLATION " + str(C) if best[0] > V-3-k else "attained" if best[0] == V-3-k else "not attained"}', flush=True)
    elif mode == 'XB':
        lst = [(y, X, bl) for y in range(V) for X, kk, bl, sp in path_subsets(V, y) if not sp]
        if V > 11: lst = rng.sample(lst, 1500)
        def score(M):
            vals = [abs(M.w(1 << y) + M.w(1 << y, X)) + bl for y, X, bl in lst]; return (max(vals), sum(vals))
        best, C = climb(V, score, TT, target=V - 3)
        print(f'XB V={V}: best max(|w+w^X| + blocks) over non-sparse X = {best[0]}  bound = {V-3}  {"VIOLATION " + str(C) if best[0] > V-3 else "attained" if best[0] == V-3 else "not attained"}', flush=True)
    elif mode == 'HS':
        for h in range(1, V // 2 + 1):
            types = {}
            for U in sparse_h(V, h):
                gaps = []; Ul = [v for v in range(V) if U >> v & 1]
                g = tuple((Ul[(i + 1) % h] - Ul[i]) % V or V for i in range(h))
                key = min(min(g[i:] + g[:i], tuple(reversed(g[i:] + g[:i]))) for i in range(h)); types.setdefault(key, U)
            res = []
            for key, U in sorted(types.items())[:6]:
                def score(M): return (abs(M.deg()),)
                bound = h * (V - 2 - h) // 2
                best, C = climb(V, score, TT / max(1, min(6, len(types))), keep_sign=U, target=bound)
                # sanity: U really is a half-space set (first coordinate) and (A2) holds
                M = Map(C, rand_u(rng)); assert all((C[i][0] > 0) == bool(U >> i & 1) for i in range(V)) and M.deg(U) == 0
                res.append((key, best[0]))
                if best[0] > bound: print('VIOLATION of Corollary', V, h, U, C)
            f = h * b - h * (h - 1) // 2
            print(f'HS V={V} h={h}: Corollary bound {h*(V-2-h)//2}, f_b(h) = {f}; best |deg C| by gap type of the sparse half-space set: {res}', flush=True)
    elif mode == 'DEG':
        def score(M): return (abs(M.deg()),)
        best, C = climb(V, score, TT)
        M = Map(C, rand_u(rng)); sizes = {}
        for _ in range(4000):
            l = [rng.gauss(0, 1) for _ in range(4)]; U = 0
            for i, c in enumerate(C):
                if sum(a * x for a, x in zip(l, c)) > 0: U |= 1 << i
            assert M.deg(U) == 0
            sizes.setdefault(bin(U).count('1'), U)
        f = {h: h * b - h * (h - 1) // 2 for h in sizes}
        bad = sorted(h for h in sizes if best[0] > f[h])
        print(f'DEG V={V} b={b}: best |deg| = {best[0]} (published lower bound for the max at odd V: {(V-1)*(V-3)//8}); half-space set sizes seen: {sorted(sizes)}; '
              f'sizes h where |deg| > f_b(h): {bad} {[(h, f[h]) for h in bad]}', flush=True)
        print('   map:', C)
