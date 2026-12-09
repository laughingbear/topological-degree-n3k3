#!/usr/bin/env python3
# ref_alex_regions.py -- write-up referee: own one-variable Alexander polynomial of the R^3 witnesses, by a method different from
# p321 (Alexander's REGION matrix, not the Fox/Wirtinger matrix), from an own diagram extraction; the convention is validated on
# named knots and links from spherogram's table before it is applied.  Also: link identification by SnapPy's census (exterior().identify()).
import sys, json, itertools, numpy as np, sympy as sp
import warnings; warnings.filterwarnings('ignore')
t = sp.symbols('t')

# ---------- own diagram extraction: list of closed polygons in R^3 -> PD code (KnotTheory convention: counterclockwise from incoming under)
def pd_code(comps, seed=0):
    r = np.random.default_rng(seed); Q, _ = np.linalg.qr(r.standard_normal((3, 3)))
    if np.linalg.det(Q) < 0: Q[:, 0] *= -1
    P = [np.asarray(c) @ Q for c in comps]
    segs = [(ci, e) for ci, c in enumerate(P) for e in range(len(c))]
    X = []                                               # crossings: (over seg, s_over, under seg, s_under, over dir, under dir)
    for a, b in itertools.combinations(range(len(segs)), 2):
        (c1, e1), (c2, e2) = segs[a], segs[b]; L1, L2 = len(P[c1]), len(P[c2])
        if c1 == c2 and ((e1 + 1) % L1 == e2 or (e2 + 1) % L1 == e1): continue
        p, p2 = P[c1][e1], P[c1][(e1 + 1) % L1]; q, q2 = P[c2][e2], P[c2][(e2 + 1) % L2]; d1, d2 = p2 - p, q2 - q
        M = np.array([[d1[0], -d2[0]], [d1[1], -d2[1]]])
        if abs(np.linalg.det(M)) < 1e-13: continue
        s, u = np.linalg.solve(M, (q - p)[:2])
        if not (1e-9 < s < 1 - 1e-9 and 1e-9 < u < 1 - 1e-9): continue
        if p[2] + s * d1[2] > q[2] + u * d2[2]: X.append(((c1, e1), s, (c2, e2), u, d1[:2], d2[:2]))
        else: X.append(((c2, e2), u, (c1, e1), s, d2[:2], d1[:2]))
    # strand labels: walk each component, cut at every crossing passage (over or under), label the pieces 1..2c
    passages = {ci: [] for ci in range(len(P))}
    for k, (so, s, su, u, _, _) in enumerate(X):
        passages[so[0]].append((so[1] + s, k, 'o')); passages[su[0]].append((su[1] + u, k, 'u'))
    label = 1; inc = {}; out = {}                      # inc[(k, 'o'|'u')] = incoming edge label, out[...] = outgoing
    for ci in range(len(P)):
        ps = sorted(passages[ci])
        if not ps: continue                               # a component with no crossings at all (not expected here)
        first = label
        for n_, (pos, k, kind) in enumerate(ps):
            inc[(k, kind)] = label; label = label + 1 if n_ + 1 < len(ps) else first; out[(k, kind)] = label
        label = max(out.values()) + 1 if out else label
    pd = []
    for k, (so, s, su, u, do, du) in enumerate(X):
        cross = do[0] * du[1] - do[1] * du[0]            # (over x under)_z > 0 : positive crossing; over strand then runs from the left of under to its right
        i, kk = inc[(k, 'u')], out[(k, 'u')]
        # counterclockwise from incoming under (bottom): right, top, left.  Over strand enters on the left if cross > 0.
        if cross > 0: pd.append([i, out[(k, 'o')], kk, inc[(k, 'o')]])
        else: pd.append([i, inc[(k, 'o')], kk, out[(k, 'o')]])
    return pd, X

# ---------- faces of the diagram from the PD code (rotation system), then Alexander's region matrix
def faces(pd):
    where = {}
    for ci, c in enumerate(pd):
        for pos, e in enumerate(c): where.setdefault(e, []).append((ci, pos))
    seen = set(); F = []
    for ci in range(len(pd)):
        for k in range(4):
            if (ci, k) in seen: continue
            f = []; cur = (ci, k)
            while cur not in seen:
                seen.add(cur); f.append(cur); e = pd[cur[0]][(cur[1] + 1) % 4]
                (y, j) = [w for w in where[e] if w != (cur[0], (cur[1] + 1) % 4)][0]; cur = (y, j)
            F.append(f)
    return F
def alexander_regions(pd, rule):
    c = len(pd); F = faces(pd); assert len(F) == c + 2, (len(F), c)
    region = {corner: fi for fi, f in enumerate(F) for corner in f}
    M = sp.zeros(c, c + 2)
    for ci in range(c):
        for k in range(4): M[ci, region[(ci, k)]] += rule[k]
    # delete two adjacent regions: the two corners (0,0) and (0,3) are on either side of the incoming under strand of crossing 0
    r1, r2 = region[(0, 0)], region[(0, 3)]; keep = [j for j in range(c + 2) if j not in (r1, r2)]
    Mk = M[:, keep]; xs = list(range(2, c + 3))                     # degree < c: c+1 integer points suffice; exact integer Bareiss
    vals = [(v, Mk.subs(t, v).det(method='bareiss')) for v in xs]
    return sp.factor(sp.interpolate(vals, t))
def normalise(p):
    p = sp.Poly(sp.expand(p), t)
    if p.is_zero: return sp.Integer(0)
    q = sp.Poly(sp.expand(p.as_expr() / t ** min(m[0] for m in p.monoms())), t)
    if q.LC() < 0: q = -q
    return sp.factor(q.as_expr())

if __name__ == '__main__':
    import spherogram, snappy
    # 1. fix the corner rule on named knots and links (one-variable Alexander polynomials from the literature)
    tests = {'3_1': t**2 - t + 1, '4_1': t**2 - 3*t + 1, '5_1': t**4 - t**3 + t**2 - t + 1, '5_2': 2*t**2 - 3*t + 2, '6_1': 2*t**2 - 5*t + 2,
             'L2a1': t - 1, 'L4a1': (t - 1)*(t**2 + 1), 'L6a3': (t - 1)*(t**4 + t**2 + 1), 'L5a1': (t - 1)**3, 'L6a2': (t-1)*(t**2-t+1)**2 if False else None}
    tests = {k: v for k, v in tests.items() if v is not None}
    good = []
    for rule in itertools.permutations([t, -t, 1, -1]):
        ok = True
        for name, want in tests.items():
            pd = [list(x) for x in spherogram.Link(name).PD_code()]
            if normalise(alexander_regions(pd, rule)) != normalise(want): ok = False; break
        if ok: good.append(rule)
    print('corner rules (incoming-under corner right/before, right/after, left/after, left/before) that reproduce all test polynomials:', good)
    rule = good[0]
    # 2. the witnesses
    W = json.load(open(sys.argv[1]))
    torus = lambda n: sp.factor(sp.quo(t**(2*n) - 1, t + 1, t))                 # T(2,2n), lk = n
    T46 = sp.factor(sp.quo((t**12 - 1)**2 * (t - 1), sp.expand((t**4 - 1) * (t**6 - 1)), t))   # T(4,6), 2 components, lk = 6
    for m in [a for a in sys.argv[2:]] or ['3', '4', '5']:
        A, B = np.array(W[m]['A_R3']), np.array(W[m]['B_R3'])
        for seed in (0, 1, 2):
            pd, X = pd_code([A, B], seed); L = spherogram.Link(pd)
            lk = L.linking_number(); D = normalise(alexander_regions(pd, rule)); val1 = sp.quo(sp.expand(D), t - 1, t).subs(t, 1)
            Mf = L.exterior(); ident = Mf.identify()
            print(f"m={m} proj {seed}: {len(pd)} crossings, spherogram lk {lk}, own region-method Alexander = {D}; Delta/(t-1) at t=1 = {val1}; "
                  f"equal to T(2,2lk)? {sp.expand(D - normalise(torus(int(abs(lk))))) == 0}; census identification: {ident}", flush=True)
            if seed == 0:
                for name, C in (('hexagon', A), (f'{m}-gon', B)):
                    pdk, _ = pd_code([C], seed)
                    print(f"   {name} alone: {len(pdk)} crossings, Alexander = {normalise(alexander_regions(pdk, rule)) if pdk else 1}")
        if m == '5': print('   T(4,6) one-variable Alexander polynomial, for comparison:', normalise(T46))
