"""cell424.py -- P424a (Opus 5.5): is the single-cell polytope C_m integral?  usage: python cell424.py  -> p424/cell424.log"""
import itertools, random, time, collections
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
L = open('p424/cell424.log', 'w')
def log(*a):
    s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python cell424.py   (cloud claude-science kernel, cwd = workdir)')
def rows(m):
    R = []
    for p, q, r, s in itertools.combinations(range(m), 4):
        a = [0] * m; a[p], a[q], a[r], a[s] = 1, -1, 1, -1; R.append(a)
    return R
def patterns(m):  # +-1 cyclic sequences with <= 2 sign changes
    P = set()
    for v in itertools.product((1, -1), repeat=m):
        if sum(v[i] != v[(i + 1) % m] for i in range(m)) <= 2: P.add(v)
    return sorted(P)
def check_lemma1(m, P):  # patterns satisfying all rows == patterns with <= 2 changes
    R = rows(m); ok = set(v for v in itertools.product((1, -1), repeat=m) if all(abs(sum(a * x for a, x in zip(r, v))) <= 2 for r in R))
    return ok == set(P)
def solve(c, m, A):
    AA = np.vstack([A, -A]); b = 2 * np.ones(AA.shape[0])
    res = linprog(-np.array(c, float), A_ub=AA, b_ub=b, bounds=[(-1, 1)] * m, method='highs'); assert res.status == 0
    y = [max(Fr(-float(v)).limit_denominator(1000), Fr(0)) for v in res.ineqlin.marginals]
    resid = [Fr(ci) for ci in c]
    for k, yk in enumerate(y):
        if yk:
            row = AA[k]
            for i in range(m): resid[i] -= yk * int(row[i])
    bound = 2 * sum(y) + sum(abs(v) for v in resid)
    return -res.fun, bound, res.x
def exact_feasible(x, m, R):
    xs = [Fr(float(v)).limit_denominator(1000) for v in x]
    if any(abs(v) > 1 for v in xs): return None
    for r in R:
        if abs(sum(a * v for a, v in zip(r, xs))) > 2: return None
    return xs
rng = random.Random(424)
for m in range(4, 13):
    t0 = time.time(); R = rows(m); A = np.array(R, float); P = patterns(m)
    l1 = check_lemma1(m, P) if m <= 12 else None
    objs = itertools.product((-1, 0, 1), repeat=m) if m <= 9 else (tuple(rng.randint(-3, 3) for _ in range(m)) for _ in range(20000))
    n = nfrac = ncert = 0; first = None
    for c in objs:
        if not any(c): continue
        n += 1; imax = max(sum(ci * vi for ci, vi in zip(c, v)) for v in P)
        lpv, bound, x = solve(c, m, A)
        if bound == imax: ncert += 1; continue
        if lpv > imax + 1e-7:
            xs = exact_feasible(x, m, R)
            if xs is not None and sum(Fr(ci) * v for ci, v in zip(c, xs)) > imax:
                nfrac += 1
                if first is None: first = (c, imax, [str(v) for v in xs], str(sum(Fr(ci) * v for ci, v in zip(c, xs))))
                continue
        log('  m %d c %s: LP %.6f, int %d, rounded dual bound %s: UNDECIDED' % (m, c, lpv, imax, bound))
    log('m = %d: rows %d, <=2-change patterns %d (Lemma 1 exact check: %s); objectives %d; integral (exact dual = integer max) %d; '
        'FRACTIONAL (exact primal point beats integer max) %d; %.0f s' % (m, len(R), len(P), l1, n, ncert, nfrac, time.time() - t0))
    if first: log('   first fractional: c %s, integer max %s, exact point %s, value %s' % first)
