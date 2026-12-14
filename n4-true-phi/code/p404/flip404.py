"""P404c': is Phi_true <= k^2 on a game-2 path? Phi_true = max_h X(h), X(h) = U - 2 #(pairs with sign != iota), so Phi_true <= U - 2
iff the all-iota pattern is unrealisable (P403 Gordan), and Phi_true <= U - 4 = k^2 (when U = k^2 + 4) iff in addition every one-flip
pattern is unrealisable. For each pair p: exact Gordan certificate (lambda >= 0, sum 1, sum lambda_q s_q alpha_q = 0) for the pattern
s = iota with s_p flipped; if HiGHS finds none, maximise the margin and verify a rational h exactly (realisation => Phi_true >= U - 2).
usage: python p404/flip404.py CERT.json OUT.json LOG [MAXFLIPS=1]"""
import sys, os, json
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..'); sys.path.insert(0, os.path.join(ROOT, 'p403'))
CERT, OUTJ, LOGF = sys.argv[1], sys.argv[2], sys.argv[3]; MAXF = int(sys.argv[4]) if len(sys.argv) > 4 else 1; LOG = open(LOGF, 'w')
import itertools
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python p404/flip404.py ' + ' '.join(sys.argv[1:]))
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def pairs(G):  # as p403/cert403.pairs
    n = len(G) - 1; out = []
    for i in range(1, n + 1):
        for j in range(i + 2, n + 1):
            a, b, c, d = G[i-1], G[i], G[j-1], G[j]
            dep = [det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c)]
            sg = [1 if x > 0 else -1 for x in dep]; assert all(x != 0 for x in dep)
            if all(s == sg[0] for s in sg): out.append(((i, j), [sg[0]*x for x in dep], -sg[0]))
    return out
def exact_nullvec(rows, ncol):
    M = [r[:] for r in rows]; piv = []; r = 0
    for c in range(ncol):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = 1 / M[r][c]; M[r] = [x*inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f*y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    free = [c for c in range(ncol) if c not in piv]; basis = []
    for fc in free:
        v = [Fr(0)]*ncol; v[fc] = Fr(1)
        for i, pc in enumerate(piv): v[pc] = -M[i][fc]
        basis.append(v)
    return basis
d = json.load(open(CERT)); G = [[Fr(x) for x in p] for p in d['g']]; N = len(G); k = (N - 2)//2
prs = pairs(G); m = len(prs); U = m
log('path %s  N %d  k %d  U %d  k^2 %d  (U - 2 = %d, U - 4 = %d)' % (CERT, N, k, U, k*k, U-2, U-4))
base = []
for (i, j), al, io in prs:
    v = [Fr(0)]*N
    for q, idx in enumerate((i-1, i, j-1, j)): v[idx] += io*al[q]
    base.append(v)
def gordan(signs, tries=6):
    """exact Gordan certificate; the float LP is solved with several objectives (the first all-zero) so that a degenerate float
    support (exact null dimension 0 or > 1) can be retried; returns (ok, info)"""
    cols = [[s*x for x in c] for s, c in zip(signs, base)]
    scale = [max(abs(float(x)) for x in c) for c in cols]
    A = np.array([[float(cols[p][r])/scale[p] for p in range(m)] for r in range(N)])
    rs = np.random.default_rng(404); last = ''
    for t in range(tries):
        cobj = np.zeros(m) if t == 0 else rs.random(m)
        res = linprog(cobj, A_eq=np.vstack([A, np.ones((1, m))]), b_eq=np.r_[np.zeros(N), 1.0], bounds=[(0, None)]*m,
                      method='highs-ds' if t % 2 == 0 else 'highs-ipm')
        if res.status != 0: return False, 'lp status %d' % res.status
        S = [p for p in range(m) if res.x[p] > (1e-12 if t == 0 else 1e-9)]
        basis = exact_nullvec([[cols[p][r] for p in S] for r in range(N)], len(S))
        if len(basis) != 1: last = 'null dim %d on support %d' % (len(basis), len(S)); continue
        v = basis[0]
        if not (all(x >= 0 for x in v) or all(x <= 0 for x in v)): last = 'mixed signs on support'; continue
        if sum(v) < 0: v = [-x for x in v]
        tot = sum(v); lam = [Fr(0)]*m
        for p, x in zip(S, v): lam[p] = x/tot
        resid = [sum(lam[p]*cols[p][r] for p in range(m)) for r in range(N)]
        if all(x >= 0 for x in lam) and sum(lam) == 1 and all(x == 0 for x in resid):
            return True, {'%d,%d' % prs[p][0]: str(lam[p]) for p in range(m) if lam[p] != 0}
        last = 'exact check failed'
    return False, last
def realise(signs):
    """max margin t: s_q (alpha_q . h) >= t, |h| <= 1; verify a rational h exactly"""
    A = np.array([[-float(s*x) for x in c] for s, c in zip(signs, base)])  # -s alpha . h + t <= 0
    Aub = np.hstack([A, np.ones((m, 1))]); c = np.zeros(N + 1); c[-1] = -1
    res = linprog(c, A_ub=Aub, b_ub=np.zeros(m), bounds=[(-1, 1)]*N + [(None, None)], method='highs')
    if res.status != 0 or res.x[-1] <= 1e-9: return None, res.x[-1] if res.status == 0 else None
    h = [Fr(x).limit_denominator(10**6) for x in res.x[:N]]
    vals = [s * sum(x*y for x, y in zip(cl, h)) for s, cl in zip(signs, base)]
    return (h if all(v > 0 for v in vals) else None), res.x[-1]
out = dict(N=N, k=k, U=U, flips={}); realised = []; summary = {}
ok0, c0 = gordan([1]*m); log('all-iota pattern: unrealisable certificate %s' % ok0)
alltrue = ok0
for nf in range(1, MAXF + 1):
    n_unreal = 0; tot = 0
    for combo in itertools.combinations(range(m), nf):
        tot += 1; s = [1]*m
        for p in combo: s[p] = -1
        ok, cert = gordan(s)
        if ok: n_unreal += 1
        else:
            h, marg = realise(s); key = '|'.join('%d,%d' % prs[p][0] for p in combo)
            out['flips'][key] = dict(gordan=str(cert), margin=marg, h=[str(x) for x in h] if h else None)
            log('flips %s: NO certificate (%s); LP margin %s; exact h verified: %s' % (key, cert, marg, h is not None))
            if h is not None: realised.append(key)
    summary[nf] = (n_unreal, tot); alltrue = alltrue and n_unreal == tot
    log('%d-flip patterns: %d of %d unrealisable (exact certificates)' % (nf, n_unreal, tot))
bound = U - 2*(MAXF + 1)
if alltrue: log('=> Phi_true <= U - 2*(MAXF+1) = %d  (k^2 = %d): %s' % (bound, k*k, 'R1* HOLDS on this path' if bound <= k*k else 'still above k^2'))
elif realised: log('=> some pattern realised exactly: %s (Phi_true >= U - 2*#flips of the smallest one)' % realised)
else: log('=> undecided (no certificate and no exact realisation for some pattern)')
out.update(all_iota_unrealisable=ok0, summary=summary, realised=realised, maxflips=MAXF, bound_if_all_unrealisable=bound); json.dump(out, open(OUTJ, 'w'), indent=1)
