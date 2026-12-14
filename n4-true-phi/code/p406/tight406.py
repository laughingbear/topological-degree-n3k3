"""P406 (A)+(B) (prereg 2026-12-12 10:04 PT).  Own driver; uses the batch-15 referee library lib15 (exact) and model2d.planar_data.
(A) control: exact Phi_true on K6 (expect 21).
(B) every vertex of Theorem C maps (k = 3..KMAX) and of the Add-28 tight mixed maps V9 (deg 5) and V11 (deg 9):
    x_v exact from R^4 (facets {a,a+1,c,c+1} avoiding v), the planar path (g, h) at v (planar_data, exact binary rationals),
    X(h) == x_v check, U, winding w = -sum iota; at x_v = k^2: exact Phi_true (cutting planes seeded with h, + solver-free DFS).
usage: python p406/tight406.py KMAX MAXIT          (cwd work/)"""
import sys, os, json, time, math, types
H406 = os.path.dirname(os.path.abspath(__file__))
REF = os.path.join(H406, 'ref15', 'referee-batch15-2026-12-12'); sys.path.insert(0, os.path.join(REF, 'code'))
from lib15 import *
import numpy as np
KMAX, MAXIT = int(sys.argv[1]), int(sys.argv[2])
log = logger(os.path.join(H406, 'out', 'tight406.log'))
log('# command: python p406/tight406.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
shim = types.ModuleType('ref4lib')                     # the referee's two-function stand-in for model2d's helper module
def _unit(X): X = np.atleast_2d(np.asarray(X, float)); return X / np.linalg.norm(X, axis=1)[:, None]
def _perp_basis(M):
    M = np.asarray(M, float); Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); return Q[:, 1:4].T.copy()
shim.unit = _unit; shim.perp_basis = _perp_basis; shim.np = np; sys.modules['ref4lib'] = shim
sys.path.insert(0, os.path.join(REF, 'oracle')); import model2d as M2

def x_v_4d(C, v):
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

def exact_phi(G, h0, tag):
    """exact Phi_true seeded with heights h0 (referee's cutting planes + solver-free DFS)"""
    t0 = time.time(); F = Flip(G); X0, _ = X_of_h(F.P, h0)
    r = F.exact_phi(maxit=MAXIT, seed_h=h0)
    if not r.get('exact'):
        log('      %s: exact Phi_true NOT finished (%s; lower %s; %d iterations; %.0f s)' % (tag, r['status'], r.get('lower'), r['iters'], time.time() - t0))
        return dict(phi=None, lower=r.get('lower'), status=r['status'])
    fmax = (F.U - (r['phi'] + 2)) // 2
    ok, nodes = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0)
    hX = r['h']; x4, _ = check_4d(G, hX)
    log('      %s: Phi_true = %d %s (seed X %d; %d certificates; DFS flips <= %d: %s, %s nodes; optimum h recounted in R^4: %d; %.0f s)'
        % (tag, r['phi'], 'EXACTLY' if ok else '(MILP only)', X0, len(F.certlist), fmax, ok, nodes, x4, time.time() - t0))
    return dict(phi=r['phi'], verified=bool(ok), ncerts=len(F.certlist), h=[str(x) for x in hX])

out = dict(control=None, maps=[])
# (A)
G, _ = load_path(os.path.join(REF, 'inputs', 'kill398_k6.json')); F = Flip(G)
X0, h0 = F.milp_lower()[:2]
log('(A) K6 control: U %d, MILP+greedy lower %d' % (F.U, X0))
out['control'] = exact_phi(G, h0, 'K6')
# (B)
maps = [('ThmC_k%d' % k, thmC(k)) for k in range(3, KMAX + 1)]
tm = json.load(open(os.path.join(H406, 'in', 'tightmaps_add28.json')))
maps += [('Add28_tight_V9_deg5', [[float.fromhex(x) for x in r] for r in tm['V9']]), ('Add28_tight_V11_deg9', [[float.fromhex(x) for x in r] for r in tm['V11']])]
for name, Cf in maps:
    V = len(Cf); k = (V - 3) // 2; C = [tuple(Fr(z) for z in row) for row in Cf]
    log('(B) %s: V %d, k %d, k^2 %d' % (name, V, k, k * k)); rows = []
    for v in range(V):
        t0 = time.time()
        xv = x_v_4d(C, v); G, h = planar_exact(Cf, v); chirotope(G); F = Flip(G); X, eta = X_of_h(F.P, h)
        w = -sum(F.iota); nfl = sum(1 for p in range(F.U) if eta[p] != F.iota[p])
        row = dict(v=v, x_v=xv, X=X, U=F.U, w=w, flips=nfl)
        log('   v %2d: x_v (R^4) %3d | X(h) %3d %s | U %3d (U - k^2 %+d) | w %+d | flips of the actual h %d'
            % (v, xv, X, 'ok' if X == xv else 'MISMATCH', F.U, F.U - k * k, w, nfl))
        if xv == k * k:
            row['phi'] = exact_phi(G, h, 'v %d' % v)
        rows.append(row)
    out['maps'].append(dict(name=name, V=V, k=k, rows=rows))
    json.dump(out, open(os.path.join(H406, 'out', 'tight406.json'), 'w'), indent=0)
log('done')
