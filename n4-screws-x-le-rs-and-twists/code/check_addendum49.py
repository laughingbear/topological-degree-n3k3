"""Addendum 49, section 5: author-side checks (NUMERICAL).

Build the linking library first:   gcc -O2 -shared -fPIC -o lkd.so lkd.c -lm
Run from this directory:           python3 check_addendum49.py > ../logs/check_addendum49.log

P = P(V; rho-1, rho), V = 2n even, 2 <= rho <= n/2, vertices p_t, t = 0..V-1 (unit-modulus coordinates).
Determinants are float64 on unit-size vectors (rounding error about 1e-15); the smallest values met are printed.
"""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lkw
from lkw import screw, safe


def verts(V, rho):
    t = 2 * np.pi * np.arange(V) / V
    return np.stack([np.cos((rho - 1) * t), np.sin((rho - 1) * t), np.cos(rho * t), np.sin(rho * t)], axis=1)


def test_triangles_and_minors(Vmax=120):
    meet = []; cases = 0; s01 = set(); s02 = set(); s12 = set(); m01 = m02 = kmin = imin = 1e9
    for V in range(8, Vmax + 2, 2):
        n = V // 2
        for rho in range(2, n // 2 + 1):
            p = verts(V, rho); cases += 1
            imin = min(imin, abs(np.linalg.det(np.stack([p[0], p[1], p[2], p[3]]))))
            ms = np.arange(3, V - 1)                       # 3 <= m <= V-2
            rep = lambda v: np.tile(v, (len(ms), 1))
            M = np.stack([p[ms], p[(ms + 1) % V], rep(p[0]), rep(p[1]), rep(p[2])], axis=2)   # columns of a 4x5 matrix
            c = np.stack([(-1) ** i * np.linalg.det(np.delete(M, i, axis=2)) for i in range(5)], axis=1)  # kernel vector
            kmin = min(kmin, np.abs(c).max(axis=1).min())
            tol = 1e-11
            same = (c >= -tol).all(axis=1) | (c <= tol).all(axis=1)     # a nonnegative relation would be a common point
            meet += [(V, rho, int(m)) for m in ms[same]]
            d01 = np.linalg.det(np.stack([rep(p[0]), rep(p[1]), p[ms], p[(ms + 1) % V]], axis=1))
            d02 = np.linalg.det(np.stack([rep(p[0]), rep(p[2]), p[ms], p[(ms + 1) % V]], axis=1))
            d12 = np.linalg.det(np.stack([rep(p[1]), rep(p[2]), p[ms], p[(ms + 1) % V]], axis=1))
            s01 |= set(np.sign(d01).tolist()); s02 |= set(np.sign(d02).tolist()); s12 |= set(np.sign(d12).tolist())
            m01 = min(m01, np.abs(d01).min()); m02 = min(m02, np.abs(d02).min())
    print('TEST 1  even V=8..%d, 2<=rho<=n/2: %d cases | edges -e_m (3<=m<=V-2) meeting the closed triangle (p0,p1,p2): %s'
          % (Vmax, cases, meet))
    print('        smallest largest-kernel-component: %.3g | smallest |det(p0,p1,p2,p3)|: %.3g' % (kmin, imin))
    print('TEST 2  signs of det[p0,p1,pm,pm+1]: %s  det[p0,p2,pm,pm+1]: %s  det[p1,p2,pm,pm+1]: %s | smallest values %.3g, %.3g'
          % (sorted(s01), sorted(s02), sorted(s12), m01, m02))


def test_diagonal_lemma(Nmax=500):
    worst = (1e9, None); viol = []
    for N in range(2, Nmax + 1):
        X = np.pi / N; e = np.arange(1, N)[:, None]; q = np.arange(1, N)[None, :]
        lhs = np.abs(np.sin(e * q * X)) / np.sin(q * X); rhs = np.sin(e * X) / np.sin(X)
        diff = rhs - lhs
        if (diff < -1e-9).any(): viol.append(N)
        eqcase = (e == 1) | (e == N - 1) | (q == 1) | (q == N - 1)
        inner = np.where(eqcase, np.inf, diff / rhs)
        if np.isfinite(inner).any():
            i = np.unravel_index(np.argmin(inner), inner.shape)
            if inner[i] < worst[0]: worst = (float(inner[i]), (N, int(i[0]) + 1, int(i[1]) + 1))
    print('TEST 3  Diagonal Lemma, N=2..%d, all e, q: violations %s | smallest relative margin away from e,q in {1,N-1}: %.3g at (N,e,q)=%s'
          % (Nmax, viol, worst[0], worst[1]))


def test_x2(Vmax=120):
    bad = []; deg = []; cases = 0; ends = 0
    for V in range(8, Vmax + 2, 2):
        n = V // 2
        for rho in range(2, n // 2 + 1):
            P = screw(V, rho - 1, rho); H, Q = P.halves()
            a = safe(lkw.lk, P, H.neg()); b = safe(lkw.lk, P, Q.neg()); xx = safe(lkw.x, P); cases += 1; ends += (2 * rho == n)
            if a is None or b is None or xx is None: deg.append((V, rho))
            elif not (a == b == xx == rho * (rho - 1)): bad.append((V, rho, xx, a, b))
    print('TEST 4  linking code, even V=8..%d, 2<=rho<=n/2: %d cases (%d with rho=n/2) | curves touching: %s | x, lk(P,AH), lk(P,AQ) != rho(rho-1): %s'
          % (Vmax, cases, ends, deg, bad))
    print('        x2(M_8) =', safe(lkw.x2, screw(8, 1, 2)))
    out = []
    for k in range(2, 21):
        G = screw(4 * k, k, k + 1); T = G.twist()
        out.append((k, safe(lkw.x, G), safe(lkw.x2, T), k * (k + 1) + 1.5 * 2 * k * (k - 1) - 4 * k * k))
    print('        Gamma_k exact, k=2..20: (k, x, x2 of twist, x + 1.5*x2* - V^2/4):', out)


if __name__ == '__main__':
    test_triangles_and_minors(); test_diagonal_lemma(); test_x2()
