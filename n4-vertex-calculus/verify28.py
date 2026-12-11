"""Addendum 28 (n4-vertex-calculus): verification script.  Run:  python3 -I verify28.py   (numpy only; ~5 s).

Checks, in floating point with explicit margins (every cone test and determinant is required to be away from 0 by > 1e-10):
 A. Theorem 28.14 (Theorem C closed form): same-sign; det(Phi(s1..s4)) = 16 prod_{l<m} sin(s_m - s_l); x_v = k^2, w_v = k at every
    vertex (V = 7..17); crossing pairs at every vertex = the k^2 pairs of arcs at even index distance, all positive (V = 7..31).
 B. Random maps (V = 7..15, both parities): Theorem 28.1 (2 deg = signed count over W_n), Lemma 28.7 (L1), Lemma 28.8 (L2, odd and
    even bound), Lemma 28.9 (L3, odd V), Theorem 28.11 (insertion calculus (i)-(iii)), Proposition 28.12 (I1 and sum_v w_v = 4 deg + X),
    Theorem 28.4 (4 deg < F + 3q/2).
 C. Certificates (certificates/*.npy): the counterexamples of Section 5 and the tight mixed maps of Section 6.
The exact cell enumerations quoted in the README (min N' over all cells) are the reviewers' (referee/batch2, referee/batch3)."""
import os, sys, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'code'))
from p347lib import facets, unit, thmC, D_of, evaluate, link_counts, _U, notin
from p348lib import evaluate_full

FAILS = []
def check(cond, msg):
    if not cond:
        FAILS.append(msg); print('  FAIL:', msg)

def oriented(C):
    """reflect the 4th coordinate if needed so that deg >= 0 (reflection flips every determinant)."""
    d = deg_raw(C)
    return (C * np.array([1, 1, 1, -1.0]), -d) if d < 0 else (C, d)

def deg_raw(C, u=None):
    V = len(C); FA = facets(V); M = C[FA]; s = np.sign(np.linalg.det(M))
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))
    U = _U if u is None else u
    LU = np.einsum('fij,nj->fni', Minv, U)
    assert np.abs(LU).min() > 1e-10
    dU = (s[:, None] * (LU > 0).all(2)).sum(0)
    assert (dU == dU[0]).all(), 'degree not constant in u'
    return int(dU[0])

def facet_data(C):
    V = len(C); FA = facets(V); M = C[FA]; det = np.linalg.det(M)
    assert np.abs(det).min() > 1e-12
    s = np.sign(det).astype(int); Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))
    L = np.einsum('fij,vj->fvi', Minv, C)                     # coordinates of every C_v in every facet basis
    return FA, s, L

def W_count(C, n):
    """signed count of facets t with +n or -n in cone(C_t)  (Theorem 28.1: = 2 deg)."""
    V = len(C); FA = facets(V); M = C[FA]; s = np.sign(np.linalg.det(M))
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1))); L = Minv @ n
    assert np.abs(L).min() > 1e-10
    hit = (L > 0).all(1) | (L < 0).all(1)
    return int((s * hit).sum())

def n1_count(C, u):
    """X = n_1(u): signed number of facets in whose basis u has exactly one negative coordinate."""
    V = len(C); FA = facets(V); M = C[FA]; s = np.sign(np.linalg.det(M))
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1))); L = Minv @ u
    assert np.abs(L).min() > 1e-10
    return int((s * ((L < 0).sum(1) == 1)).sum())

def fan_degs(C, v):
    """(deg_B(+C_v), deg_B(-C_v)) over the 2k-1 fan facets {v-1, v+1, j, j+1} of the deleted map (relabelled v+1 -> 0, ..., v-1 -> V-2)."""
    V = len(C); order = [(v + 1 + i) % V for i in range(V - 1)]; Cp = C[order]; Vp = V - 1; M = C[v]
    dp = dm = 0
    for j in range(1, Vp - 2):
        B = Cp[[j, j + 1, Vp - 1, 0]]; st = int(np.sign(np.linalg.det(B))); lam = np.linalg.solve(B.T, M)
        assert np.abs(lam).min() > 1e-10
        if (lam > 0).all(): dp += st
        elif (lam < 0).all(): dm += st
    return dp, dm, Cp

def row_sigmas(C, v):
    """for each row e = (a, a+1) not through v: (sigma_e^+(v), sigma_e^-(v), position of v in the row's column path)."""
    V = len(C); FA, s, L = facet_data(C); k = (V - 3) // 2; out = {}
    for t, (F, st) in enumerate(zip(FA, s)):
        if v in F: continue
        lam = L[t, v]
        hit = 1 if (lam > 0).all() else (-1 if (lam < 0).all() else 0)
        if not hit: continue
        for a in (F[0], F[2]):                                    # the facet lies in the rows of both of its edges
            sp, sm = out.get(a, (0, 0))
            out[a] = (sp + st, sm) if hit > 0 else (sp, sm + st)
    res = []
    for a in range(V):
        if v in (a, (a + 1) % V): continue
        sp, sm = out.get(a, (0, 0)); i = (v - (a + 2)) % V
        res.append((a, sp, sm, i))
    return res

print('A. Theorem C (closed form)')
rng = np.random.default_rng(28)
for _ in range(200):
    sv = rng.uniform(0, 2 * np.pi, 4); Phi = np.array([[np.cos(t), np.sin(t), np.cos(3 * t), np.sin(3 * t)] for t in sv])
    pr = np.prod([np.sin(sv[m] - sv[l]) for l in range(4) for m in range(l + 1, 4)])
    check(abs(np.linalg.det(Phi) - 16 * pr) < 1e-9, 'determinant formula')
for V in range(7, 33, 2):
    k = (V - 3) // 2; C = unit(thmC(V)); theta = np.pi * (V + 1) / V
    Phi = np.array([[np.cos(i * theta), np.sin(i * theta), np.cos(3 * i * theta), np.sin(3 * i * theta)] for i in range(V)])
    check(np.abs(unit(Phi) - C).max() < 1e-12, f'C_i = Phi(i theta) up to scale, V={V}')
    FA, s, L = facet_data(C)
    check(len(set(s.tolist())) == 1, f'same-sign, V={V}')
    sg = 1 if deg_raw(C) > 0 else -1
    for v in range(V):
        order = [(v + 1 + l) % V for l in range(V - 1)]; pos = {p: l for l, p in enumerate(order)}
        cross = []
        for t, F in enumerate(FA):
            if v in F: continue
            lam = L[t, v]
            if (lam > 0).all() or (lam < 0).all():
                i, j = sorted((pos[F[0]] + 1, pos[F[2]] + 1)); cross.append((i, j, int(s[t]) * sg))
        even = {(i, j) for i in range(1, V - 1) for j in range(i + 2, V - 1) if (j - i) % 2 == 0}
        check({(i, j) for i, j, _ in cross} == even and all(z == 1 for _, _, z in cross) and len(even) == k * k,
              f'Theorem C crossing set, V={V}, v={v}')
    if V <= 17:
        x, d = evaluate(C); w = link_counts(C)
        check(d == D_of(V) and (x == k * k).all() and (w == k).all(), f'Theorem C: deg = D, x_v = k^2, w_v = k, V={V}')
print('   done; failures so far:', len(FAILS))

print('B. Random maps')
nmaps = 0
for V in (7, 8, 9, 10, 11, 12, 13, 15):
    k = (V - 3) // 2; F = V * (V - 3) // 2
    for trial in range(40):
        C = unit(rng.standard_normal((V, 4)))
        try:
            C, d = oriented(C); FA, s, L = facet_data(C)
            ev = evaluate(C)
        except AssertionError:
            continue
        if ev is None: continue
        x, d2 = ev; w = link_counts(C); nmaps += 1
        check(d2 == d, 'orientation')
        for _ in range(3):                                              # Theorem 28.1
            n = unit(rng.standard_normal((1, 4)))[0]
            try: check(W_count(C, n) == 2 * d, f'2 deg = sum over W_n, V={V}')
            except AssertionError: pass
        check(((x + w) == 2 * d).all(), f'L1, V={V}')                    # Lemma 28.7
        bound = k if V % 2 else (V - 4) // 2
        check((np.abs(w) <= bound).all(), f'L2, V={V}')                 # Lemma 28.8
        q = int((s < 0).sum()) if d >= 0 else int((s > 0).sum())
        check(4 * d < F + 1.5 * q, f'Theorem 28.4, V={V}')               # Theorem 28.4
        if V % 2:
            for v in range(V):                                          # Lemma 28.9
                for a, sp, sm, i in row_sigmas(C, v):
                    b = k if i % 2 == 0 else k - 1
                    check(sp <= b and sm <= b, f'L3, V={V}')
            u = unit(rng.standard_normal((1, 4)))[0]                    # Proposition 28.12
            X = n1_count(C, u)
            check(w.sum() == 4 * d + X, f'sum w = 4 deg + X, V={V}')
            for v in range(V):
                Dl = k - w
                check(2 * (k * k - x[v]) == Dl.sum() - Dl[v] + (X - k - Dl[v]), f'I1, V={V}')
        for v in range(V):                                              # Theorem 28.11
            dp, dm, Cp = fan_degs(C, v)
            try: dP = deg_raw(Cp)
            except AssertionError: continue
            check(x[v] == 2 * dP - (dp + dm), f'insertion (i), V={V}')
            check(d == dP - dm, f'insertion (ii), V={V}')
            check(w[v] == dp - dm, f'insertion (iii), V={V}')
            check(abs(dp) <= k and abs(dm) <= k if V % 2 else True, f'insertion (iv), V={V}')
print('   random maps checked:', nmaps, '; failures so far:', len(FAILS))

print('C. Certificates')
def load(name): return unit(np.load(os.path.join(HERE, 'certificates', name)))
for name, c in (('V1_counterexample_V11.npy', 1), ('V1prime_c1_counterexample_V13.npy', 2),
                ('V1prime_c1_counterexample_V15.npy', 2), ('V1second_c3_counterexample_V17.npy', 4)):
    C = load(name); V = len(C); k = (V - 3) // 2
    x, d, q, fx = evaluate_full(C)
    print(f'   {name}: V={V} deg={d} (D-(k-1) = {D_of(V) - (k - 1)}) q={q} fx={fx.tolist()} min fx={fx.min()}')
    check(fx.min() >= c, f'{name}: min fx >= {c}')
    check(d >= D_of(V) - (k - 1) or c == 1, f'{name}: near-extremal')
for V in (9, 11, 13):
    C, d = oriented(load(f'lemmaY_counterexample_V{V}.npy')); k = (V - 3) // 2
    dp, dm, Cp = fan_degs(C, 0); dP = deg_raw(Cp); x, _ = evaluate(C)
    print(f'   lemmaY_counterexample_V{V}: deg={d} y_0={dp + dm} (-k = {-k}, floor -(2k-1) = {-(2 * k - 1)}) deg(G minus 0)={dP} x_0={x[0]}')
    check(d >= 1 and dp + dm == -(2 * k - 1), f'Lemma Y counterexample V={V}')
    check(x[0] == 2 * dP - (dp + dm), f'Lemma Y map identity V={V}')
for name in ('R1star_tight_mixed_V9_deg5.npy', 'R1star_tight_mixed_V11_deg9.npy'):
    C = load(name); V = len(C); k = (V - 3) // 2; x, d, q, fx = evaluate_full(C)
    print(f'   {name}: V={V} deg={d} (D={D_of(V)}) q={q} max x_v={x.max()} (k^2 = {k * k})')
    check(d == D_of(V) - 1 and q > 0 and x.max() == k * k, f'{name}: tight at D-1 with q > 0')
# lune bound: a row with sigma^+ + sigma^- above its one-sided bound
worst = None
for name in ('V1prime_c1_counterexample_V13.npy', 'V1prime_c1_counterexample_V15.npy', 'V1second_c3_counterexample_V17.npy'):
    C, d = oriented(load(name)); V = len(C); k = (V - 3) // 2
    for v in range(V):
        for a, sp, sm, i in row_sigmas(C, v):
            b = k if i % 2 == 0 else k - 1; ex = sp + sm - b
            if worst is None or ex > worst[0]: worst = (ex, name, v, a)
print('   per-row two-sided ("lune") excess, max over the three near-extremal certificates:', worst)
check(worst[0] >= 1, 'lune bound refuted')
print()
print('ALL CHECKS PASSED' if not FAILS else f'{len(FAILS)} FAILURES')
