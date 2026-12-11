"""T7 (b) on actual U = 5 paths: own climbs to U = 5 (and attempts at U = 6), plus the authors' stored U = 5 paths (data only)."""
import sys, json, collections, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref5'); from ref5lib import *
N = 6; rng = np.random.default_rng(31415)
def U_of(g): return sum(d['cross'] for d in pair_table(g).values())
found = collections.Counter(); phis = collections.Counter(); maxU = 0; climbs = 0; alt_ok = 0; nU5 = 0; cert_support = collections.Counter()
while climbs < 400:
    g = unit(rng.standard_normal((N, 3))); u = U_of(g); climbs += 1
    for it in range(2000):
        g2 = g.copy(); l = rng.integers(N); g2[l] = unit(g2[l] + 0.3 * rng.standard_normal(3)); u2 = U_of(g2)
        if u2 >= u: g, u = g2, u2
        if u >= 6: break
    maxU = max(maxU, u)
    if u >= 5 and min_minor(g) > 1e-9:
        r = analyse(g); cr = tuple(r['cross']); io = tuple(r['iota'][p] for p in cr); found[(cr, io)] += 1; nU5 += 1
        phi, eta = phi_lp(r); phis[phi] += 1
        # alternation along the hexagon: order the five H-edges along the polygon cycle and check consecutive products = -1
        cyc = link_cycles(r['fac'], N)[0][1]; Fm = {F_of(*p, N): p for p in cr}
        seq = [r['iota'][Fm[F]] for F in cyc if F in Fm]      # five consecutive H-edges (the sixth edge 14 is not in H)
        # rotate so that the non-H edge is last
        k0 = [t for t, F in enumerate(cyc) if F not in Fm][0]; cyc2 = cyc[k0 + 1:] + cyc[:k0]
        seq = [r['iota'][Fm[F]] for F in cyc2]
        if all(a * b == -1 for a, b in zip(seq, seq[1:])): alt_ok += 1
        # Farkas certificate for eta = iota: y >= 0, sum y = 1, sum_F y_F iota_F x_F = 0  (support)
        X = np.array([r['iota'][p] * r['normals'][p] for p in cr]); m = len(cr)
        from scipy.optimize import linprog
        res = linprog(np.zeros(m), A_eq=np.vstack([X.T, np.ones((1, m))]), b_eq=np.r_[np.zeros(3), 1.0], bounds=[(0, None)] * m, method='highs')
        if res.status == 0: cert_support[tuple(p for p, y in zip(cr, res.x) if y > 1e-7)] += 1
print(f'own climbs: {climbs}, max U reached {maxU}, U = 5 paths {nU5}')
print(f'  U = 5 types (crossing set, iota): {dict(found)}')
print(f'  Phi_LP on U = 5 paths: {dict(phis)};  iota alternates along the five consecutive hexagon edges: {alt_ok}/{nU5}')
print(f'  Farkas certificate supports for eta = iota: {dict(cert_support)}')
# authors' stored U = 5 paths (numbers only)
keep = json.load(open('/home/claude/pkg/batch5-review-2026-12-10/code/p352/v7probe_s3521.json'))['keep']
st = collections.Counter()
for k in keep:
    g = np.array(k['g'], float); r = analyse(g); cr = tuple(r['cross']); st[(cr, tuple(r['iota'][p] for p in cr), phi_lp(r)[0], k['U'], k['Phi'])] += 1
print(f'stored P352 paths (v7probe_s3521.json keep, {len(keep)}): (cross, iota, my Phi, their U, their Phi) -> count: {dict(st)}')
