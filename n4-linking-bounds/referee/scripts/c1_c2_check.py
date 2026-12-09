
# c1_c2_check.py -- C1 (fan identity) and C2 (tetrahedron lemma, numeric + chirotope form)
import sys, itertools, collections, numpy as np
sys.path.insert(0, 'scripts'); from reflib import *
rng = np.random.default_rng(20261209)
# ---- C1: >= 100,000 random cells, three distributions
tot = collections.Counter()
for name, gen in [('gauss', lambda N: (rng.standard_normal((N, 8, 4)), rng.standard_normal((N, 2, 4)))),
                  ('clustered', lambda N: (rng.standard_normal((N, 1, 4)) + 0.3 * rng.standard_normal((N, 8, 4)), -rng.standard_normal((N, 1, 4)) * 0 + 0.5 * rng.standard_normal((N, 2, 4)))),
                  ('near-flat', lambda N: (rng.standard_normal((N, 8, 4)) * np.array([1, 1, 1, 0.02]), rng.standard_normal((N, 2, 4))))]:
    N = 60000; P, C = gen(N); c = collections.Counter()
    for i in range(1, 7):
        s = sink(P[:, 0], P[:, i], P[:, i + 1], C[:, 0], C[:, 1]); f = pierce(P[:, 0], P[:, i], P[:, i + 1], -C[:, 0], -C[:, 1])
        c.update(zip(s.tolist(), f.tolist()))
    print('C1', name, 'cells', sum(c.values()), dict(c)); tot.update(c)
print('C1 total cells', sum(tot.values()), 'joint (sink, pierce):', dict(tot), 'mismatches', sum(v for (a, b), v in tot.items() if a != b))
# ---- C2 numeric: >= 50,000 cases
N = 200000; T = rng.standard_normal((N, 4, 4)); x, y = rng.standard_normal((2, N, 4)); a, b, c_, d = (T[:, k] for k in range(4))
o = sgn_det(a, b, c_, d)
lhs = pierce(b, c_, d, x, y) - pierce(a, c_, d, x, y) + pierce(a, b, d, x, y) - pierce(a, b, c_, x, y)
rhs = (-o * (incone(T, y) - incone(T, x))).astype(int)
print('C2 numeric: cases', N, 'violations', int((lhs != rhs).sum()), 'nonzero rhs', int((rhs != 0).sum()), 'wrong-sign version (lhs == -rhs != 0):', int(((lhs == -rhs) & (rhs != 0)).sum()))
# biased sample: y inside cone T (rhs nonzero often)
w = rng.uniform(0.05, 1, (N, 4)); y2 = np.einsum('nk,nkj->nj', w, T)
lhs2 = pierce(b, c_, d, x, y2) - pierce(a, c_, d, x, y2) + pierce(a, b, d, x, y2) - pierce(a, b, c_, x, y2); rhs2 = (-o * (incone(T, y2) - incone(T, x))).astype(int)
print('C2 numeric, y in cone T: cases', N, 'violations', int((lhs2 != rhs2).sum()), 'nonzero rhs', int((rhs2 != 0).sum()))
# ---- C2 chirotope form on a 6-set 0<1<2<3<4<5 (a,b,c,d,J,K); own enumeration of the 3-term Grassmann-Pluecker relations
pts = range(6); S4 = list(itertools.combinations(pts, 4)); ix = {s: i for i, s in enumerate(S4)}
def perm_sign(t):
    t = list(t); s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s
bits = ((np.arange(2 ** 15)[:, None] >> np.arange(15)) & 1) * 2 - 1          # all sign maps on the 15 sorted 4-subsets
def chi(t): return bits[:, ix[tuple(sorted(t))]] * perm_sign(t)
valid = np.ones(2 ** 15, bool); nrel = 0
for lam in itertools.combinations(pts, 2):                                     # relation: common pair lam, four others p<q<s<t
    p, q, s, t = [z for z in pts if z not in lam]; nrel += 1
    t1 = chi(lam + (p, q)) * chi(lam + (s, t)); t2 = -chi(lam + (p, s)) * chi(lam + (q, t)); t3 = chi(lam + (p, t)) * chi(lam + (q, s))
    valid &= ~((t1 == t2) & (t2 == t3))                                        # t1 + t2 + t3 = 0 needs both signs present
print('C2 chirotope: 3-term relations on the 6-set:', nrel, '; sign maps satisfying all:', int(valid.sum()))
a, b, c_, d, J, K = pts
def pi(u, v, w):                                                               # sink of cell (v,w,J,K) seen from u
    G = (v, w, J, K); g = chi(G); ok = np.ones(2 ** 15, bool)
    for m in range(4): ok &= chi(G[:m] + (u,) + G[m + 1:]) == -g
    return g * ok
def inT(X):                                                                    # -X in cone T: X substituted for each vertex gives -chi(T)
    Tt = (a, b, c_, d); o = chi(Tt); ok = np.ones(2 ** 15, bool)
    for m in range(4): ok &= chi(Tt[:m] + (X,) + Tt[m + 1:]) == -o
    return ok.astype(int)
lhs = pi(b, c_, d) - pi(a, c_, d) + pi(a, b, d) - pi(a, b, c_); rhs = -chi((a, b, c_, d)) * (inT(K) - inT(J))
print('   lemma holds on', int(((lhs == rhs) & valid).sum()), 'fails on', int(((lhs != rhs) & valid).sum()), '; nonzero rhs', int(((rhs != 0) & valid).sum()))
print('   (control) among the', int((~valid).sum()), 'sign maps violating GP the identity fails on', int(((lhs != rhs) & ~valid).sum()))
# which relations are needed? drop one relation at a time and see whether the lemma can fail
need = []
for drop in itertools.combinations(pts, 2):
    v2 = np.ones(2 ** 15, bool)
    for lam in itertools.combinations(pts, 2):
        if lam == drop: continue
        p, q, s, t = [z for z in pts if z not in lam]
        t1 = chi(lam + (p, q)) * chi(lam + (s, t)); t2 = -chi(lam + (p, s)) * chi(lam + (q, t)); t3 = chi(lam + (p, t)) * chi(lam + (q, s))
        v2 &= ~((t1 == t2) & (t2 == t3))
    if ((lhs != rhs) & v2).any(): need.append(drop)
print('   relations (by common pair) whose removal alone lets the lemma fail:', need)
# realizability control: chirotopes of random real 6-point configurations are among the valid maps
X = rng.standard_normal((20000, 6, 4)); code = np.zeros(20000, int)
for s_ in S4: code |= ((np.sign(np.linalg.det(X[:, list(s_)])) > 0).astype(int) << ix[s_])
print('   real 6-point configurations: all valid:', bool(valid[code].all()), '; distinct chirotopes seen:', len(np.unique(code)))
