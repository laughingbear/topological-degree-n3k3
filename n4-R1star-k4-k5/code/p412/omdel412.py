"""P412 POST-HOC PH4 (prereg note 4, 14:54 PT): deletion statements over oriented-matroid liftings (5-set rule).
dep / table5 / setup are copied VERBATIM from p414/om414.py (P414, Opus).  eta_S = sg_S * sigma_S on a positive 4-set S, sg_S = sign of
dep_S[0], sigma = circuit signs obeying every 5-set table.  D1om = max over liftings of min_l D_l, D2om likewise (MILP, float; the
witness is re-checked exactly against all tables and the D_l recomputed as integers).
usage (cwd math-lab/): python p412/omdel412.py TAG json i0 [i1 ...]   |   TAG thmC k N1 [N2 ...]  (prefixes of Theorem C k)"""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core412 import *
TAG = sys.argv[1]; LOGF = open('p412/out/omdel412_%s.log' % TAG, 'w'); TLIM = float(os.environ.get('OM_TLIM', '140'))
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p412/omdel412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)   OM_TLIM=%s' % TLIM)
def dep(G, Q):
    a, b, c, d = (G[x] for x in Q)
    return (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
def table5(G, T, D):
    rows = []
    for c in T:
        Q = tuple(x for x in T if x != c); v = [Fr(0)] * 5
        for coef, l in zip(D[Q], Q): v[T.index(l)] = coef
        rows.append((Q, v))
    A0, A1 = rows[0][1], rows[1][1]
    assert A0[0] == 0 and A1[1] == 0 and A0[1] != 0 and A1[0] != 0
    co = []
    for Q, v in rows:
        b = v[0] / A1[0]; a = v[1] / A0[1]
        assert all(v[t] == a * A0[t] + b * A1[t] for t in range(5)), 'not in the 2-dim span'
        co.append((a, b))
    allowed = set()
    for p in itertools.product((1, -1), repeat=5):
        vs = [(s * x, s * y) for s, (x, y) in zip(p, co)]
        for i in range(5):
            cr = [vs[i][0] * vs[j][1] - vs[i][1] * vs[j][0] for j in range(5) if j != i]
            assert all(x != 0 for x in cr), 'parallel dependencies (non-generic)'
            if all(x > 0 for x in cr): allowed.add(p); break
    assert len(allowed) == 10, 'table has %d patterns' % len(allowed)
    return [Q for Q, _ in rows], allowed
def setup(G):
    N = len(G); circ = list(itertools.combinations(range(N), 4)); D = {Q: dep(G, Q) for Q in circ}
    assert all(all(x != 0 for x in D[Q]) for Q in circ), 'non-generic 4-set'
    tabs = [table5(G, T, D) for T in itertools.combinations(range(N), 5)]
    return circ, D, tabs
def solve_om(circ, Dp, tabs, forms, tlim):
    """max over liftings sigma of min over forms; a form is dict S -> coefficient of eta_S = sg_S sigma_S"""
    ix = {Q: q for q, Q in enumerate(circ)}; nq = len(circ); nrows = sum(32 - len(al) for _, al in tabs) + len(forms)
    A = lil_matrix((nrows, nq + 1)); lo = np.full(nrows, -np.inf); hi = np.full(nrows, np.inf); r = 0
    for subs, al in tabs:
        for p in itertools.product((1, -1), repeat=5):
            if p in al: continue
            rhs = 1
            for Q, s in zip(subs, p):
                if s == 1: A[r, ix[Q]] = -1; rhs -= 1
                else: A[r, ix[Q]] = 1
            lo[r] = rhs; r += 1
    for F in forms:                      # t <= sum_S c_S sg_S (2 x_S - 1)
        A[r, nq] = 1; cst = 0
        for S, v in F.items():
            w = v * (1 if Dp[S][0] > 0 else -1); A[r, ix[S]] = -2 * w; cst += w
        hi[r] = -cst; r += 1
    c = np.zeros(nq + 1); c[nq] = -1; integ = np.ones(nq + 1); integ[nq] = 0; lb = np.zeros(nq + 1); ub = np.ones(nq + 1); lb[nq] = -1000; ub[nq] = 1000
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integ, bounds=Bounds(lb, ub), options=dict(time_limit=tlim, mip_rel_gap=0))
    db = getattr(res, 'mip_dual_bound', None)
    if res.x is None: return None, None, res.status, (-db if db is not None else None)
    return -res.fun, {Q: (1 if res.x[ix[Q]] > 0.5 else -1) for Q in circ}, res.status, (-db if db is not None else None)
def one(G, name):
    t0 = time.time(); N = len(G); n = N - 1; pos, H, cycles = structure(G); full = list(range(N)); circ, Dp, tabs = setup(G)
    D1s = [lin(H, Hof(G, full[:l] + full[l + 1:], pos)) for l in range(N)]; D2s = [lin(H, Hof(G, full[:l] + full[l + 2:], pos)) for l in range(N - 1)]
    out = dict(name=name, N=N, U=len(H))
    for key, Ds, bud in (('D1om', D1s, cn(n)), ('D2om', D2s, n - 2)):
        val, sigma, st, ub = solve_om(circ, Dp, tabs, Ds, TLIM); out[key + '_st'] = int(st); out[key + '_ub'] = ub; out[key + '_bud'] = bud
        if sigma is None: out[key] = None; continue
        assert all(tuple(sigma[Q] for Q in subs) in al for subs, al in tabs), 'witness violates a 5-set table'
        eta = {S: (1 if Dp[S][0] > 0 else -1) * sigma[S] for S in pos}; ok, vals = verify(cycles, Ds, eta)
        out[key] = min(vals); out[key + '_all'] = vals; out[key + '_edge_ok'] = bool(ok); out[key + '_X'] = sum(io * eta[S] for S, io in H.items())
        if min(vals) > bud: out[key + '_sigma'] = {','.join(map(str, Q)): s for Q, s in sigma.items()}
    log('%s: N %d U %d | D1om %s (c_n %d; status %s, dual ub %s) all %s X %s | D2om %s (n-2 %d; status %s, dual ub %s) all %s X %s | witnesses obey the edge rule: %s %s | %.0f s'
        % (name, N, len(H), out['D1om'], cn(n), out['D1om_st'], out['D1om_ub'], out.get('D1om_all'), out.get('D1om_X'), out['D2om'], n - 2, out['D2om_st'], out['D2om_ub'], out.get('D2om_all'), out.get('D2om_X'),
           out.get('D1om_edge_ok'), out.get('D2om_edge_ok'), time.time() - t0))
    return out
out = []
if sys.argv[2] == 'thmC':
    G = thmC(int(sys.argv[3]))
    for N in map(int, sys.argv[4:]): out.append(one(G[:N], 'ThmC_k%s_prefix%d' % (sys.argv[3], N)))
else:
    S = json.load(open(sys.argv[2]))
    for q in map(int, sys.argv[3:]): out.append(one(frG(S[q]['g']), '%s#%d' % (os.path.basename(sys.argv[2]), q)))
json.dump(out, open('p412/out/omdel412_%s.json' % TAG, 'w'), indent=0)
