# usage: python3 test_all.py SEED SECONDS VMIN VMAX
# Per map, EXHAUSTIVELY over y / sparse X / sparse U:  inputs (A1),(A2),(W); Lemma F; Lemma X; Theorem P and its key step;
# Corollary; block version of Lemma X (section 6).
import sys, time, random, itertools
from topdeg import *
rng = random.Random(int(sys.argv[1])); T = float(sys.argv[2]); VMIN, VMAX = int(sys.argv[3]), int(sys.argv[4])
SP = {V: sparse_cyclic(V) for V in range(VMIN, VMAX + 1)}
PS = {V: [path_subsets(V, y) for y in range(V)] for V in range(VMIN, VMAX + 1)}
FA = {V: facets(V) for V in range(VMIN, VMAX + 1)}
from collections import Counter
cnt = Counter(); fails = []; eqP = Counter(); eqX = Counter(); maxP = {}; maxXb = Counter()
def fail(name, *info):
    cnt['FAIL ' + name] += 1
    if len(fails) < 20: fails.append((name, info)); print('FAIL', name, info, flush=True)
t0 = time.time()
while time.time() - t0 < T:
    V = rng.randint(VMIN, VMAX); C = gen(V, rng); full = (1 << V) - 1
    try:
        M = Map(C, rand_u(rng), FA[V]); M2 = Map(C, rand_u(rng), FA[V])
        fans = [[fan(C, y, s) for s in (1, -1)] for y in range(V)]
    except Degenerate: continue
    cnt['maps V=%d' % V] += 1
    # --- well-definedness (independence of u)
    d0 = M.deg()
    if d0 != M2.deg(): fail('deg depends on u', C)
    w1 = [M.w(1 << y) for y in range(V)]
    if w1 != [M2.w(1 << y) for y in range(V)]: fail('w_y depends on u', C)
    w2 = {}
    for x in range(V):
        for y in range(x + 1, V):
            w2[(x, y)] = w2[(y, x)] = M.w(1 << x | 1 << y)
            if w2[(x, y)] != M2.w(1 << x | 1 << y): fail('w_xy depends on u', C)
    # --- (A1): full formula on random U, and the link form
    for _ in range(6):
        U = rng.getrandbits(V) or 1; tot = 0; Ul = [v for v in range(V) if U >> v & 1]
        for r in range(1, 5):
            for Tt in itertools.combinations(Ul, r):
                m = bits(Tt)
                if M.is_face(m): tot += (-1) ** (r - 1) * M.w(m)
        cnt['A1 tests'] += 1
        if M.deg() - M.deg(U) != tot: fail('A1', C, Ul)
    for y in range(V):
        for x in range(V):
            if x != y:
                cnt['A1-link tests'] += 1
                if M.w(1 << y, 1 << x) != w1[y] - w2[(x, y)]: fail('A1 link', C, x, y)
    # --- (A2): half-space sets; and the Corollary whenever the half-space set happens to be sparse
    for _ in range(10):
        l = [rng.randint(-50, 50) for _ in range(4)]; U = 0
        for i, c in enumerate(C):
            if sum(a * b for a, b in zip(l, c)) > 0: U |= 1 << i
        cnt['A2 tests'] += 1
        if M.deg(U) != 0: fail('A2', C, l)
        h = bin(U).count('1')
        if U and U & (((U << 1) | (U >> (V - 1))) & full) == 0:
            cnt['Corollary tests (sparse half-space set)'] += 1
            if abs(d0) > h * (V - 2 - h) // 2: fail('Corollary', C, l)
    # --- (W) both fans, on C and on one randomly flipped map (explicitly negated vectors)
    for y in range(V):
        for si, s in enumerate((1, -1)):
            cnt['W tests'] += 1
            if sum(f[3] for f in fans[y][si] if f[2]) != w1[y]: fail('W', C, y, s)
    N = rng.getrandbits(V); Cn = flip(C, N)
    for y in range(V):
        for s in (1, -1):
            cnt['W tests'] += 1
            if fan_w(Cn, y, s) != M.w(1 << y, N): fail('W on flipped map', C, N, y, s)
    # --- Lemma F and the fold rule
    for y in range(V):
        prev = None
        for (j, j1, cov, s, tj, tj1) in fans[y][0]:
            if cov:
                cnt['F covering slots'] += 1
                if not (s == tj1 == -tj): fail('F', C, y, j)
                if prev is not None and prev == s: fail('fold', C, y, j)
            prev = s if cov else None
        if 2 * abs(w1[y]) > V - 3: fail('Lemma W', C, y)
    # --- Lemma X (all y, all sparse X in the path), block version (all X), and the key step of Theorem P
    for y in range(V):
        yb = 1 << y
        for X, k, blocks, sp in PS[V][y]:
            wx = M.w(yb, X); val = abs(w1[y] + wx)
            if sp:
                cnt['X tests'] += 1
                if val > V - 3 - k: fail('X', C, y, X)
                if val == V - 3 - k: eqX[(V, k)] += 1
                if wx - w1[y] != -sum(w2[(x, y)] for x in range(V) if X >> x & 1): fail('P key step', C, y, X)
            else:
                cnt['Xblock tests (non-sparse X)'] += 1
                if val > V - 3 - blocks: fail('Xblock', C, y, X); maxXb['viol'] += 1
                if val == V - 3 - blocks: cnt['Xblock equality'] += 1
                cnt['key step FALSE for non-sparse X'] += wx - w1[y] != -sum(w2[(x, y)] for x in range(V) if X >> x & 1)
    # --- Theorem P (all sparse U), with S(U) also via singles and pairs
    for U in SP[V]:
        h = bin(U).count('1'); S = d0 - M.deg(U); cnt['P tests'] += 1
        Ul = [v for v in range(V) if U >> v & 1]
        if S != sum(w1[v] for v in Ul) - sum(w2[p] for p in itertools.combinations(Ul, 2)): fail('P: S = singles - pairs', C, Ul)
        if 2 * abs(S) > h * (V - 2 - h): fail('P', C, Ul, S)
        if abs(S) == h * (V - 2 - h) // 2: eqP[(V, h)] += 1
        maxP[(V, h)] = max(maxP.get((V, h), 0), abs(S))
print('seed', sys.argv[1], 'V', VMIN, VMAX)
for k in sorted(cnt): print(f'  {k}: {cnt[k]}')
print('  Theorem P: max |S(U)| seen / bound, by (V,h):', {k: (maxP[k], k[1] * (k[0] - 2 - k[1]) // 2) for k in sorted(maxP)})
print('  Theorem P equality count by (V,h):', dict(sorted(eqP.items())))
print('  Lemma X equality count by (V,|X|):', dict(sorted(eqX.items())))
print('  TOTAL FAILURES:', sum(v for k, v in cnt.items() if k.startswith('FAIL')))
