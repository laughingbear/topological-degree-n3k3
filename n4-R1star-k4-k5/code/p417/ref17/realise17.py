"""Exact realisability of a sign pattern by heights (OWN).
For a pattern eta on a set of circuits S (4-sets) with dependence vectors c_S (here: alpha_S for positive S, the Cramer vector in
increasing order otherwise), eta is a height pattern iff some h in R^N has eta_S (c_S . h_S) > 0 for every S.
 - feasible: an LP finds h; it is rounded to a rational and EVERY sign is rechecked in Fractions;
 - infeasible: Gordan's alternative gives y >= 0, y != 0 with sum_S y_S eta_S c_S = 0 (as a vector in R^N).  The LP's y is
   restricted to its support, the exact rational null space of that support is computed, and a nonnegative null vector is
   verified in Fractions.  Either way the answer is exact."""
import itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from core17 import det3

def cramer(G, S):
    a, b, c, d = (G[x] for x in S)
    return (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))

def dep_vec(G, S, positive_normalise=True):
    v = cramer(G, S)
    if positive_normalise and all(x > 0 for x in v): return v
    if positive_normalise and all(x < 0 for x in v): return tuple(-x for x in v)
    return v

def null_space_exact(M):
    """M: list of rows (Fractions), returns a basis of the right null space"""
    R = [list(r) for r in M]; nr = len(R); nc = len(R[0]) if nr else 0
    piv = []; r = 0
    for c in range(nc):
        p = next((i for i in range(r, nr) if R[i][c] != 0), None)
        if p is None: continue
        R[r], R[p] = R[p], R[r]; inv = 1 / R[r][c]; R[r] = [x * inv for x in R[r]]
        for i in range(nr):
            if i != r and R[i][c] != 0:
                f = R[i][c]; R[i] = [x - f * y for x, y in zip(R[i], R[r])]
        piv.append(c); r += 1
        if r == nr: break
    free = [c for c in range(nc) if c not in piv]; basis = []
    for f in free:
        v = [Fr(0)] * nc; v[f] = Fr(1)
        for i, c in enumerate(piv): v[c] = -R[i][f]
        basis.append(v)
    return basis

def realisable(G, pattern, vecs=None):
    """pattern: dict S -> +-1.  vecs: dict S -> dependence vector (default dep_vec).  Returns ('yes', h) or ('no', cert) exactly."""
    N = len(G); Ss = sorted(pattern)
    if vecs is None: vecs = {S: dep_vec(G, S) for S in Ss}
    rows = []
    for S in Ss:
        r = [Fr(0)] * N
        for x, c in zip(S, vecs[S]): r[x] = pattern[S] * c
        rows.append(r)
    A = np.array([[float(x) for x in r] for r in rows]); A /= np.abs(A).max(axis=1, keepdims=True)
    # LP: max t s.t. A h >= t, -1 <= h <= 1
    nv = N + 1; c = np.zeros(nv); c[-1] = -1
    Aub = np.hstack([-A, np.ones((len(Ss), 1))]); bub = np.zeros(len(Ss))
    res = linprog(c, A_ub=Aub, b_ub=bub, bounds=[(-1, 1)] * N + [(None, 1)], method='highs')
    if res.status == 0 and -res.fun > 1e-9:
        for scale in (10 ** 6, 10 ** 9, 10 ** 12):
            h = [Fr(round(x * scale)) for x in res.x[:N]]
            if all(sum(a * b for a, b in zip(r, h)) > 0 for r in rows): return 'yes', h
    # Gordan certificate: y >= 0, sum y = 1, A^T y = 0
    res2 = linprog(np.zeros(len(Ss)), A_eq=np.vstack([A.T, np.ones((1, len(Ss)))]), b_eq=np.r_[np.zeros(N), 1],
                   bounds=[(0, None)] * len(Ss), method='highs-ds')
    if res2.status != 0: return 'unknown', None
    supp = [q for q in range(len(Ss)) if res2.x[q] > 1e-10]
    M = [[rows[q][x] for q in supp] for x in range(N)]
    basis = null_space_exact(M)
    cand = None
    if len(basis) == 1:
        v = basis[0]
        if all(x >= 0 for x in v) and any(x > 0 for x in v): cand = v
        elif all(x <= 0 for x in v) and any(x < 0 for x in v): cand = [-x for x in v]
    else:
        # combine the basis with the LP weights as a guide: solve exactly for the null vector closest in support pattern
        # (fallback: shrink the support by dropping the smallest weight and retry)
        order = sorted(supp, key=lambda q: res2.x[q])
        for drop in range(len(order)):
            s2 = sorted(order[drop:])
            M2 = [[rows[q][x] for q in s2] for x in range(N)]; b2 = null_space_exact(M2)
            if len(b2) == 1:
                v = b2[0]
                if all(x >= 0 for x in v) and any(x > 0 for x in v): cand = v; supp = s2; break
                if all(x <= 0 for x in v) and any(x < 0 for x in v): cand = [-x for x in v]; supp = s2; break
    if cand is None: return 'unknown', None
    # verify exactly
    tot = [sum(cand[i] * rows[q][x] for i, q in enumerate(supp)) for x in range(N)]
    assert all(t == 0 for t in tot) and all(c >= 0 for c in cand) and any(c > 0 for c in cand)
    return 'no', {Ss[q]: cand[i] for i, q in enumerate(supp) if cand[i] != 0}

def phi_true_exact(G, H, maxd=None, log=None):
    """exact Phi_true = U - 2 d by iterative deepening on the number d of flips eta = -iota; every pattern with d flips is decided
    exactly by realisable(); slow (no cuts) but fine for U <= ~20."""
    Ss = sorted(H); U = len(Ss)
    pos_vecs = {S: dep_vec(G, S) for S in Ss}
    for d in range(0, U + 1 if maxd is None else maxd + 1):
        for F in itertools.combinations(range(U), d):
            pat = {S: (-H[S] if q in F else H[S]) for q, S in enumerate(Ss)}
            st, w = realisable(G, pat, pos_vecs)
            assert st != 'unknown'
            if st == 'yes': return U - 2 * d, pat, w
        if log: log('   no pattern with %d flips is realisable (all %d excluded by exact certificates)' % (d, sum(1 for _ in itertools.combinations(range(U), d))))
    return None, None, None
