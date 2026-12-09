
# c4_check.py -- C4: planar n-gon A (vertices on the great 2-sphere x4 = 0), m-gon B; random tests of the bound; flat-model gain rule
import sys, json, collections, itertools, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
PKG = '/home/claude/pkg/linking-review-2026-12-09'; rng = np.random.default_rng(404)
def planar_A(N, n, kind):
    if kind == 'random': a = rng.standard_normal((N, n, 3))
    else:                                           # star polygon {n/k} on a small circle around a random centre, jittered
        k = rng.integers(1, max(2, (n + 1) // 2), N)[:, None]; th = 2 * np.pi * np.arange(n)[None, :] * k / n + 0.2 * rng.standard_normal((N, n))
        Q = np.linalg.qr(rng.standard_normal((N, 3, 3)))[0]; rho = rng.uniform(0.3, 1.4, (N, 1))
        loc = np.stack([np.sin(rho) * np.cos(th), np.sin(rho) * np.sin(th), np.cos(rho) * np.ones_like(th)], -1); a = np.einsum('nij,nkj->nki', Q, loc)
    return np.concatenate([a, np.zeros((N, n, 1))], -1)
def some_B(N, m, kind):
    B = rng.standard_normal((N, m, 4))
    if kind == 'zigzag': B[:, :, 3] = np.abs(B[:, :, 3]) * (1 - 2 * (np.arange(m) % 2)) * rng.uniform(0.05, 1, (N, 1))
    return B
tab = {}; viol = 0; total = 0
for n in range(4, 10):
    for m in range(3, 9):
        mx = 0
        for ka in ('random', 'star'):
            for kb in ('random', 'zigzag'):
                N = 1500; A = planar_A(N, n, ka); B = some_B(N, m, kb)
                d1 = joindeg_batch(A, -B, rng.standard_normal((N, 4))); d2 = joindeg_batch(A, -B, rng.standard_normal((N, 4)))
                assert (d1 == d2).all(); mx = max(mx, int(abs(d1).max())); viol += int((abs(d1) > (m // 2) * (n // 2)).sum()); total += N
        tab[(n, m)] = mx
print('C4 random tests: pairs', total, '; violations of |lk| <= floor(m/2) floor(n/2):', viol)
print('largest |lk| seen (rows n = 4..9, columns m = 3..8) / bound:')
for n in range(4, 10): print('   n=%d: ' % n + '  '.join(f'{tab[(n, m)]}/{(m // 2) * (n // 2)}' for m in range(3, 9)))
# ---- flat-model gain rule: base = planar octagon + eps * heights; J north (x4 > 0), K south; x = crossing point of segment JK with x4 = 0
def Dfan(p3, y):       # degree at direction y of the planar fan (p0, pi, pi+1), i = 1..n-2, orientation by det3 in the basis (e1,e2,e3)
    tot = np.zeros(len(y), int)
    for i in range(1, len(p3) - 1):
        M = np.array([p3[0], p3[i], p3[i + 1]]).T; co = np.linalg.solve(M, y.T).T; tot += np.all(co > 0, 1) * int(np.sign(np.linalg.det(M)))
    return tot
def flat_test(p3, h, eps, N=20000):
    Pf = np.c_[p3, eps * h]; j3, k3 = rng.standard_normal((2, N, 3)); sJ = rng.uniform(0.3, 1, N); sK = -rng.uniform(0.3, 1, N)
    J = np.c_[j3, sJ]; K = np.c_[k3, sK]; tt = -sK / (sJ - sK); x3 = tt[:, None] * j3 + (1 - tt)[:, None] * k3; D = Dfan(p3, -x3)
    gNS = sum(sink(Pf[0], Pf[i], Pf[i + 1], J, K) for i in range(1, len(Pf) - 1)); gSN = sum(sink(Pf[0], Pf[i], Pf[i + 1], K, J) for i in range(1, len(Pf) - 1))
    return int(((gNS != -D) | (gSN != D)).sum()), int(((gNS != D) | (gSN != -D)).sum()), collections.Counter(D.tolist())
U = np.array(json.load(open(PKG + '/code/p316_realised_configs.json'))['k5|.+-+-+']['vectors'])[:8]; Bq = np.linalg.svd(U)[2]
print('flat rule gain(N->S) = -D(-x), gain(S->N) = +D(-x);  exceptions / 20000 columns  [and exceptions of the opposite-sign rule]')
for name, p3, h in [('package base, package frame (rows of V^T from svd), det of frame = %+.0f' % np.linalg.det(Bq), U @ Bq[:3].T, (U @ Bq[3]) / abs(U @ Bq[3]).max()),
                    ('package base, frame with first axis flipped', (U @ Bq[:3].T) * np.array([-1, 1, 1]), (U @ Bq[3]) / abs(U @ Bq[3]).max())] + \
                   [(f'random planar octagon #{s}', rng.standard_normal((8, 3)), rng.uniform(-1, 1, 8)) for s in range(3)] + [('random planar hexagon', rng.standard_normal((6, 3)), rng.uniform(-1, 1, 6))]:
    for eps in (1e-3, 1e-4):
        e1, e2, Dc = flat_test(p3, h, eps); print(f'   {name}, eps={eps:g}: {e1}  [{e2}]   D values {dict(sorted(Dc.items()))}')
# ---- C3/C4 sharpness in general position: triangle + 2c-gon with |lk| = c, all vertices in the open hemisphere x1 > 0 (so: a link in R^3)
def sharp(c, seed=0, R=5.0):
    r = np.random.default_rng(seed); tri = np.array([[1, 0.3 * np.cos(t), 0.3 * np.sin(t), 0] for t in 2 * np.pi * np.arange(3) / 3 + 0.1]); A = []
    for i in range(c):
        cc = np.array([1, 0, 0, 0]) + 0.03 * np.r_[0, r.standard_normal(2), 0]; ang = 2 * np.pi * i / c + 0.3 + 0.2 * r.standard_normal(); rad = R * r.uniform(0.8, 1.25)
        d = rad * np.array([0, np.cos(ang), np.sin(ang), 0]); h = r.uniform(0.7, 1.4) * np.array([1, 1.02]); A += [cc + d + h[0] * np.array([0, 0, 0, 1]), cc - d - h[1] * np.array([0, 0, 0, 1])]   # nearly equal heights: crossing stays near cc
    A = np.array(A); allv = np.vstack([A, tri]); allv /= np.linalg.norm(allv, axis=1, keepdims=True)
    md = min(abs(np.linalg.det(allv[list(s)])) for s in itertools.combinations(range(len(allv)), 4))
    l = sum(int(pierce(tri[0], tri[1], tri[2], A[v], A[(v + 1) % len(A)])) for v in range(len(A)))
    jd = [joindeg(A, -tri, r.standard_normal(4)) for _ in range(2)]            # independent recount: lk(A, tri) as join degree of (A, -tri)
    return l, jd, md, bool((allv[:, 0] > 0).all())
for c in (2, 3, 4, 5, 6):
    l, jd, md, hemi = sharp(c); print(f'triangle + {2 * c}-gon: edges of the polygon piercing the triangle (signed) {l}, join degree {jd}, bound {c}, min |det| over all 4-subsets {md:.1e}, all vertices in an open hemisphere: {hemi}')
