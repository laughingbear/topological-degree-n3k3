# P321 (2026-12-09, Fable 5.2): one-variable Alexander polynomial of the referee's R^3 witnesses (hexagon + m-gon, |lk| = floor(3m/2)-1)
# from a generic projection (Wirtinger/Fox matrix, integer evaluation + interpolation), to compare with the (2,2n) torus link
# ((t^2n - 1)/(t + 1)). Needs sympy. Run of record: cloud kernel 12-09 ~12:00 PT; usage: python3 p321_linktype.py [m ...]
import sys, json, zipfile, numpy as np, sympy as sp
W = json.load(open('../referee/c6_break_R3_n6.json')); t = sp.symbols('t')
def diagram(comps, seed=0):
    r = np.random.default_rng(seed); Q, _ = np.linalg.qr(r.standard_normal((3, 3))); P = [c @ Q for c in comps]
    edges = [(ci, e) for ci, c in enumerate(P) for e in range(len(c))]; X = []
    for a in range(len(edges)):
        for b in range(a+1, len(edges)):
            (c1, e1), (c2, e2) = edges[a], edges[b]; L = len(P[c1])
            if c1 == c2 and (e1 == e2 or (e1+1) % L == e2 or (e2+1) % L == e1): continue
            p, p2 = P[c1][e1], P[c1][(e1+1) % L]; q, q2 = P[c2][e2], P[c2][(e2+1) % len(P[c2])]
            M = np.array([[p2[0]-p[0], -(q2[0]-q[0])], [p2[1]-p[1], -(q2[1]-q[1])]])
            if abs(np.linalg.det(M)) < 1e-14: continue
            s, u = np.linalg.solve(M, np.array([q[0]-p[0], q[1]-p[1]]))
            if 0 < s < 1 and 0 < u < 1:
                d1, d2 = p2 - p, q2 - q
                if p[2] + s*d1[2] > q[2] + u*d2[2]: over, under, so, su, do, du = (c1, e1), (c2, e2), s, u, d1, d2
                else: over, under, so, su, do, du = (c2, e2), (c1, e1), u, s, d2, d1
                X.append(dict(over=over, under=under, so=so, su=su, sign=int(np.sign(do[0]*du[1] - do[1]*du[0]))))
    return X
def alexander(comps, seed=0):
    X = diagram(comps, seed); cuts = {ci: sorted((x['under'][1] + x['su'], k) for k, x in enumerate(X) if x['under'][0] == ci) for ci in range(len(comps))}
    arc0 = {}; n = 0
    for ci in range(len(comps)): arc0[ci] = n; n += max(1, len(cuts[ci]))
    arc_of = lambda ci, pos: arc0[ci] if not cuts[ci] else arc0[ci] + (sum(1 for (p, _) in cuts[ci] if p < pos) % len(cuts[ci]))
    R = []
    for k, x in enumerate(X):
        ci = x['under'][0]; c = cuts[ci]; idx = [j for j, (p, kk) in enumerate(c) if kk == k][0]
        R.append((x['sign'], arc_of(x['over'][0], x['over'][1] + x['so']), arc0[ci] + idx, arc0[ci] + ((idx + 1) % len(c))))
    lk = sum(x['sign'] for x in X if x['over'][0] != x['under'][0]) // 2 if len(comps) > 1 else None
    if len(R) != n or len(R) < 2: return sp.Integer(1), len(X), lk
    def det_at(tv):
        M = sp.zeros(len(R), n)
        for r, (s, o, i, k2) in enumerate(R):
            if s > 0: M[r, o] += 1 - tv; M[r, i] += tv; M[r, k2] += -1
            else: M[r, o] += tv - 1; M[r, i] += 1; M[r, k2] += -tv
        return M[:-1, :-1].det(method='bareiss')
    xs = list(range(2, 3 + len(R))); return sp.factor(sp.interpolate([(v, det_at(sp.Integer(v))) for v in xs], t)), len(X), lk
for m in (sys.argv[1:] or ['3', '4']):
    A = np.array(W[m]['A_R3']); B = np.array(W[m]['B_R3'])
    for seed in (0, 1):
        d, nx, lk = alexander([A, B], seed); print(f"hexagon + {m}-gon, projection {seed}: {nx} crossings, lk {lk}, Alexander (up to +-t^k) {d}; hexagon alone {alexander([A], seed)[0]}, {m}-gon alone {alexander([B], seed)[0]}", flush=True)
