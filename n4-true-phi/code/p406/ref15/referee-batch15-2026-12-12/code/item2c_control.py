"""Item 2(c) POSITIVE CONTROL (OWN; uses context/referee-batch4-model2d.planar_data as asked, with a two-function stand-in for
its unshipped helper module ref4lib).
(1) Theorem C maps C_i = (-1)^i (cos t_i, sin t_i, cos 3t_i, sin 3t_i), t_i = pi i / V, V = 2k+3, k = 3..9.  At vertex v:
    x_v from R^4 directly (exact, on the binary-rational coordinates; facets {a,a+1,c,c+1} of C(V,4) avoiding v); planar path and
    heights by planar_data; X(h) by the package's pair formula (lib15, exact); U; the flip method (tree) must find the actual
    pattern realisable and must NOT certify Phi_true < k^2.
(2) Perturbed Theorem C maps and random maps: the same x_v == X(h) check at every vertex, and on vertices with x_v >= k^2 - 2 and
    U > x_v the flip tree must never certify a bound below x_v (it stops at the first realisable depth, which must be <= the
    flip count of the actual heights).
usage: python code/item2c_control.py [nrandom]   (from the zip root)"""
import sys, os, types, itertools, math, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
import numpy as np
log = logger(os.path.join(ROOT, 'out', 'item2c_control.log'))
log('# command: python code/item2c_control.py ' + ' '.join(sys.argv[1:]))
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 40
shim = types.ModuleType('ref4lib')
def _unit(X): X = np.atleast_2d(np.asarray(X, float)); return X / np.linalg.norm(X, axis=1)[:, None]
def _perp_basis(M):
    M = np.asarray(M, float); Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); return Q[:, 1:4].T.copy()
shim.unit = _unit; shim.perp_basis = _perp_basis; shim.np = np; sys.modules['ref4lib'] = shim
sys.path.insert(0, os.path.join(ROOT, 'oracle')); import model2d as M2

def x_v_4d(C, v):
    """x_v = sum over facets t = {a, a+1, c, c+1} of C(V,4) not containing v of s_t [C_v or -C_v in cone(C_t)] (exact)"""
    V = len(C); x = 0
    for a in range(V):
        for c in range(V):
            e1 = {a, (a + 1) % V}; e2 = {c, (c + 1) % V}
            if a >= c or e1 & e2 or v in e1 | e2: continue
            cols = [C[a], C[(a + 1) % V], C[c], C[(c + 1) % V]]
            D = det_exact([list(r) for r in cols]); assert D != 0
            A = [[cols[q][r] for q in range(4)] for r in range(4)]; lam = solve_exact(A, list(C[v])); assert all(l != 0 for l in lam)
            if all(l > 0 for l in lam) or all(l < 0 for l in lam): x += 1 if D > 0 else -1
    return x

def planar_exact(Cf, v):
    g, h, B, M = M2.planar_data(np.array(Cf, float), v)
    return [tuple(Fr(float(z)) for z in row) for row in g], [Fr(float(z)) for z in h]

def thmC(k):
    V = 2 * k + 3
    return [[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)]

log('(1) Theorem C maps')
for k in range(3, 10):
    Cf = thmC(k); C = [tuple(Fr(z) for z in row) for row in Cf]
    for v in sorted({0, 1, k}):
        xv = x_v_4d(C, v)
        G, h = planar_exact(Cf, v)
        F = Flip(G); X, eta = X_of_h(F.P, h)
        T = F.tree(3, log=None)
        rd = T['realisable'][0] if T['realisable'] else None
        nflip = sum(1 for p in range(F.U) if eta[p] != F.iota[p])
        log('  k %d v %d: x_v (R^4, exact) = %d, k^2 = %d | planar_data path: U = %d, X(h) = %d (flips %d) | flip tree: first realisable depth %s '
            '=> Phi_true = %s | certifies Phi_true < k^2: %s'
            % (k, v, xv, k * k, F.U, X, nflip, rd, (F.U - 2 * rd) if rd is not None else '?', 'YES (WRONG)' if (rd is None or F.U - 2 * rd < k * k) else 'no'))
    # the same with the convention broken pair by pair (alpha = raw dependence, iota kept): must give garbage
    G, h = planar_exact(Cf, 0)
    Pb = []
    for i in range(1, len(G)):
        for j in range(i + 2, len(G)):
            lab = (i - 1, i, j - 1, j); dep = dep4(*(G[x] for x in lab))
            if all(x > 0 for x in dep) or all(x < 0 for x in dep):
                sg = 1 if dep[0] > 0 else -1; Pb.append(((i, j), {l: c for l, c in zip(lab, dep)}, -sg))
    Xb, _ = X_of_h(Pb, h)
    log('    negative control (alpha = dep without the sign sigma): X(h) = %d (should differ from k^2 = %d)' % (Xb, k * k))

log('(2) perturbed Theorem C maps and random maps: x_v (R^4) == X(h) at every vertex; flip tree never below x_v')
rng = np.random.default_rng(152); stats = dict(maps=0, vertices=0, eq=0, tested=0, sound=0, tight_U_gt=0)
for t in range(NR):
    k = int(rng.integers(3, 6)); V = 2 * k + 3
    if t % 2 == 0: Cf = (np.array(thmC(k)) + rng.normal(scale=float(rng.choice([0.02, 0.05, 0.1, 0.2])), size=(V, 4))).tolist()
    else: Cf = rng.normal(size=(V, 4)).tolist()
    C = [tuple(Fr(z) for z in row) for row in Cf]; stats['maps'] += 1
    for v in range(V):
        try:
            xv = x_v_4d(C, v); G, h = planar_exact(Cf, v); chirotope(G); F = Flip(G); X, eta = X_of_h(F.P, h)
        except (AssertionError, ValueError):
            continue
        stats['vertices'] += 1; stats['eq'] += (X == xv)
        if xv >= k * k - 2 and F.U > xv:
            nflip = sum(1 for p in range(F.U) if eta[p] != F.iota[p])
            T = F.tree(nflip, log=None)
            rd = T['realisable'][0] if T['realisable'] else None
            stats['tested'] += 1; stats['sound'] += (rd is not None and rd <= nflip and not T['undecided'])
            stats['tight_U_gt'] += (xv == k * k)
log('  %s' % stats)
log('RESULT: x_v == X(h) on %d/%d vertices; on %d vertices with x_v >= k^2 - 2 and U > x_v the flip tree found a realisable pattern '
    'at depth <= the actual flip count on %d (%d of these vertices have x_v = k^2 exactly with U > k^2)'
    % (stats['eq'], stats['vertices'], stats['tested'], stats['sound'], stats['tight_U_gt']))

log('(3) near-tight controls with U > X: perturbed Theorem C planar paths (k = 4, 5; every generic (g, h) is a vertex of some map, Theorem 29.1),')
log('    heights raised by the exact greedy; when X(h) >= k^2 - 6 and U > X(h), the flip tree must find a realisable pattern at depth')
log('    <= (U - X)/2, i.e. never certify Phi_true < X(h).  (A control with X = k^2 AND U > k^2 cannot exist at k <= 3: Theorems')
log('    29.5 and 29.7 force U = k^2 at equality; none was found at k = 4 by code/search_tight.py either.)')
rr = random.Random(153); found = 0; ok3 = 0; tries = 0; t3 = time.time()
while found < 25 and time.time() - t3 < 180:
    tries += 1; k = rr.choice([4, 5]); N = 2 * k + 2
    g0, h0, _, _ = M2.planar_data(np.array(thmC(k)), 0); sc = rr.choice([0.1, 0.2, 0.3])
    G = [tuple(Fr(float(z + rr.gauss(0, sc))).limit_denominator(10 ** 6) for z in row) for row in g0]
    try: chirotope(G); F = Flip(G)
    except (ValueError, AssertionError): continue
    if F.U <= k * k - 6: continue
    h = [Fr(float(z * (1 + rr.gauss(0, sc)))).limit_denominator(10 ** 6) for z in h0]
    try: X, h = F.greedy_up(h)
    except ValueError: continue
    if X < k * k - 6 or F.U <= X: continue
    found += 1; d0 = (F.U - X) // 2
    T = F.tree(d0, log=None)
    rd = T['realisable'][0] if T['realisable'] else None
    good = rd is not None and rd <= d0 and not T['undecided']
    ok3 += good
    log('  k %d: U %d, X(h) = %d (k^2 %d, %d flips); flip tree: first realisable depth %s => Phi_true = %s >= X: %s'
        % (k, F.U, X, k * k, d0, rd, F.U - 2 * rd if rd is not None else '?', good))
log('RESULT (3): %d/%d near-tight controls with U > X consistent (%d random paths tried)' % (ok3, found, tries))
