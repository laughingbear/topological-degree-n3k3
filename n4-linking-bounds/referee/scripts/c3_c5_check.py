
# c3_c5_check.py -- C3 (round trip) and C5 (cyclic gains = linking number), referee's code
import sys, collections, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
rng = np.random.default_rng(31)
# ---------- C3 identity
for n in (4, 6, 8):
    N = 20000; P = rng.standard_normal((N, n, 4)); P[::2] = rng.standard_normal((N // 2, 1, 4)) * 0.5 + rng.standard_normal((N // 2, n, 4))
    J, K, L = rng.standard_normal((3, N, 4))
    w = lambda X, Y: sum(sink(P[:, 0], P[:, i], P[:, i + 1], X, Y) for i in range(1, n - 1))
    lhs = w(J, K) + w(K, L) - w(J, L)
    l = sum(pierce(-J, -K, -L, P[:, v], P[:, (v + 1) % n]) for v in range(n))
    anti = int((w(L, J) != -w(J, L)).sum())
    print(f'C3 n={n}: triples {N}, mismatches {int((lhs != l).sum())}, w(L,J) != -w(J,L): {anti}, distribution of l: {dict(sorted(collections.Counter(l.tolist()).items()))}')
# ---------- C3 sharpness: explicit triangle + n-gon with |l| = n/2 (construction: a_i = c_i + d_i + h e4, b_i = c_i - d_i - h e4)
def sharp(n, R=5.0, h=1.0, seed=0):
    r = np.random.default_rng(seed); j = n // 2
    tri = np.array([[1, 0.3 * np.cos(t), 0.3 * np.sin(t), 0] for t in 2 * np.pi * np.arange(3) / 3])      # -J, -K, -L (cone around e1 in x4 = 0)
    A = []
    for i in range(j):
        c = np.array([1, 0, 0, 0]) + 0.03 * np.r_[0, r.standard_normal(2), 0]; d = R * np.array([0, np.cos(2 * np.pi * i / j + 0.3), np.sin(2 * np.pi * i / j + 0.3), 0])
        A += [c + d + h * np.array([0, 0, 0, 1]), c - d - h * np.array([0, 0, 0, 1])]
    A = np.array(A); A /= np.linalg.norm(A, axis=1, keepdims=True)
    l = sum(int(pierce(tri[0], tri[1], tri[2], A[v], A[(v + 1) % n])) for v in range(n))
    import itertools
    allv = np.vstack([A, tri]); md = min(abs(np.linalg.det(allv[list(s)])) for s in itertools.combinations(range(len(allv)), 4))
    return l, md, A, tri
for n in (4, 6, 8, 10):
    l, md, A, tri = sharp(n); print(f'C3 sharpness: triangle + {n}-gon, l = {l} (bound {n // 2}), min |det| over all 4-subsets {md:.2e}')
    if n == 8: np.save('c3_octagon_triangle_l4.npy', np.vstack([A, tri]))
# random search for comparison
N = 400000; P = rng.standard_normal((N, 8, 4)); J, K, L = rng.standard_normal((3, N, 4))
l = sum(pierce(J, K, L, P[:, v], P[:, (v + 1) % 8]) for v in range(8)); print('C3 random search, 400,000 Gaussian (triangle, octagon): distribution of l', dict(sorted(collections.Counter(l.tolist()).items())))
# ---------- C5: cyclic gain sum vs degree of the join map at random points (no sinks, no fans)
for n in (4, 6, 8):
    mism = 0; mism2 = 0; mx = collections.defaultdict(int); cnt = 0
    for m in range(3, 9):
        N = 700; A = rng.standard_normal((N, n, 4)); B = rng.standard_normal((N, m, 4))
        th = 2 * np.pi * np.arange(n) * ((n // 2 - 1) + 0.6) / n; ph = 2 * np.pi * np.arange(m) * (max(1, (m - 1) // 2) + 0.3) / m     # every 2nd: two jittered orthogonal great circles
        A[::2] = np.c_[np.cos(th), np.sin(th), 0 * th, 0 * th] + 0.35 * rng.standard_normal((N // 2, n, 4)); B[::2] = np.c_[0 * ph, 0 * ph, np.cos(ph), np.sin(ph)] + 0.35 * rng.standard_normal((N // 2, m, 4))
        cyc = sum(sink(A[:, 0], A[:, i], A[:, i + 1], B[:, q], B[:, (q + 1) % m]) for i in range(1, n - 1) for q in range(m))
        d1 = joindeg_batch(A, B, rng.standard_normal((N, 4))); d2 = joindeg_batch(A, B, rng.standard_normal((N, 4)))
        mism += int((cyc != d1).sum()); mism2 += int((d1 != d2).sum()); cnt += N; mx[m] = max(mx[m], int(abs(d1).max()))
    print(f'C5 n={n}: pairs {cnt}, cyclic gain sum != join degree: {mism}; join degree differs between two random points: {mism2}; largest |lk| by m {dict(mx)}')
# ---------- C5 orientation: polygons in the open hemisphere x4 > 0, classical linking number in the chart x -> (x1,x2,x3)/x4 by signed crossings
def lk_R3(a, b, rng):
    Q = np.linalg.qr(rng.standard_normal((3, 3)))[0]; a = a @ Q.T; b = b @ Q.T; tot = 0
    for i in range(len(a)):
        p1, p2 = a[i], a[(i + 1) % len(a)]
        for q in range(len(b)):
            q1, q2 = b[q], b[(q + 1) % len(b)]
            M = np.array([[p2[0] - p1[0], -(q2[0] - q1[0])], [p2[1] - p1[1], -(q2[1] - q1[1])]]); s, t = np.linalg.solve(M, (q1 - p1)[:2])
            if 0 < s < 1 and 0 < t < 1:
                za = p1[2] + s * (p2[2] - p1[2]); zb = q1[2] + t * (q2[2] - q1[2]); da = p2 - p1; db = q2 - q1
                over, under = (da, db) if za > zb else (db, da)
                tot += np.sign(over[0] * under[1] - over[1] * under[0])       # right-handed crossing = +1
    assert tot % 2 == 0; return int(tot // 2)
res = collections.Counter(); nz = 0
for n in (4, 6, 8):
    for t in range(1000):
        m = int(rng.integers(3, 9)); a3 = rng.standard_normal((n, 3)); b3 = rng.standard_normal((m, 3))
        A = np.c_[a3, np.ones(n)]; Bp = np.c_[b3, np.ones(m)]                 # A and B' = -B in the hemisphere x4 > 0
        cyc = int(sum(sink(A[0], A[i], A[i + 1], -Bp[q], -Bp[(q + 1) % m]) for i in range(1, n - 1) for q in range(m)))
        fan = lk_fanA(A, Bp); cl = lk_R3(a3, b3, rng); nz += cl != 0
        res[(cyc == fan, cyc == cl, cyc == -cl)] += 1
print('C5 hemisphere test, 3000 pairs (n = 4,6,8; m = 3..8); counts of (gain sum == fan count, == lk_R3, == -lk_R3):', dict(res), '; nonzero lk:', nz)
