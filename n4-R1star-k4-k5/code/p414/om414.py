"""P414 (prereg 2026-12-12 13:40 PT): Phi_OM, the oriented-matroid lifting relaxation (Las Vergnas localization in dual form; BSY Lemma 2.6(2)).
eta on ALL circuits (4-sets) of the planar path; on every 5-set T the five circuit signs sigma_Q = sign(dep_Q . h) (dep = sorted Cramer
dependence) must form one of the 10 realisable patterns.  Exact table: write the 5 dependencies (as 5-vectors on T) in the basis
(A_0, A_1) of their 2-dim span with Fractions; pattern p is allowed iff the vectors p_r c_r lie in an open half-plane, i.e. some v_a has
cross(v_a, v_b) > 0 for all b != a.  Objective: sum over crossing pairs S of iota_S * eta_S, eta_S = sg_S * sigma_S (sg_S = sign of dep_S,
so alpha_S = sg_S dep_S > 0; same convention as p410).  MILP HiGHS, one no-good row per forbidden pattern.  NOT an exact certificate.
usage (cwd work/):  python p414/om414.py MODE TAG [args]
  thmC TAG kmin kmax | tables TAG n seed | p413 TAG zero|gap4|gap56 | p408 TAG k | paths TAG file[:idx]=phitrue ..."""
import sys, os, json, time, math, glob, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p413'))
from edgecore import *
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
MODE, TAG = sys.argv[1], sys.argv[2]
LOGF = open('p414/out/om414_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
TLIM = float(os.environ.get('OM_TLIM', '600'))
log('# command: python p414/om414.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)   OM_TLIM=%s' % TLIM)
def fx(z): return Fr(float.fromhex(z)) if isinstance(z, str) else Fr(z) if isinstance(z, int) else Fr(float(z))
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
def sig(D, Q, h):
    v = sum(c * h[l] for c, l in zip(D[Q], Q)); assert v != 0; return 1 if v > 0 else -1
def c1p(G, circ, D, tabs, ntest, rng):
    bad = 0
    for _ in range(ntest):
        h = [Fr(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6) for _ in range(len(G))]; s = {Q: sig(D, Q, h) for Q in circ}
        if any(tuple(s[Q] for Q in subs) not in al for subs, al in tabs): bad += 1
    return bad
def phi_om(G, circ, D, tabs, H, tlim):
    ix = {Q: n for n, Q in enumerate(circ)}; n = len(circ)
    nrows = sum(32 - len(al) for _, al in tabs); A = lil_matrix((nrows, n)); lo = np.zeros(nrows); r = 0
    for subs, al in tabs:
        for p in itertools.product((1, -1), repeat=5):
            if p in al: continue
            rhs = 1
            for Q, s in zip(subs, p):
                if s == 1: A[r, ix[Q]] = -1; rhs -= 1
                else: A[r, ix[Q]] = 1
            lo[r] = rhs; r += 1
    c = np.zeros(n); const = 0
    for S, io in H.items():
        sg = 1 if D[S][0] > 0 else -1; w = io * sg; c[ix[S]] -= 2 * w; const += w    # maximise sum w (2x - 1) = -(c.x) - sum w (fix 13:47)
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, np.inf), integrality=np.ones(n), bounds=Bounds(0, 1),
               options=dict(time_limit=tlim, mip_rel_gap=0))
    db = getattr(res, 'mip_dual_bound', None); ub = (-db - const) if db is not None else None
    if res.x is None: return None, res.status, ub, None
    x = np.round(res.x).astype(int)
    return int(round(-res.fun - const)), res.status, ub, {Q: (1 if x[ix[Q]] else -1) for Q in circ}
def edge_viol(D, cycles, s):
    bad = 0
    for cyc in cycles:
        eta = [(1 if D[S][0] > 0 else -1) * s[S] for S in cyc]
        if sum(eta[t] != eta[(t + 1) % len(eta)] for t in range(len(eta))) > 2: bad += 1
    return bad
out = []
def run(G, name, phi_true=None, phi_edge=None, tlim=None):
    t0 = time.time(); N = len(G); k = (N - 2) // 2
    circ, D, tabs = setup(G); pos, H, cycles = structure(G)
    bad = c1p(G, circ, D, tabs, 200, random.Random(414))
    v, st, ub, s = phi_om(G, circ, D, tabs, H, tlim or TLIM)
    ev = edge_viol(D, cycles, s) if s else None
    log('%s: k %d U %d | Phi_true %s | Phi_edge %s | Phi_OM %s (status %d, ub %s) | k^2 %d | c1p %d | edge-rule cycles violated by the OM optimum %s | %.0f s'
        % (name, k, len(H), phi_true, phi_edge, v, st, ('%.2f' % ub) if ub is not None else 'n/a', k * k, bad, ev, time.time() - t0))
    out.append(dict(name=name, k=k, U=len(H), phi_true=phi_true, phi_edge=phi_edge, phi_om=v, status=int(st), ub=ub, c1p=bad, edge_viol=ev))
def samples(src, k):
    return json.load(open('%s/out/samples%s_k%d.json' % (src, src[1:], k)))
if MODE == 'thmC':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
        M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
        if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
        Gf = C[1:] @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]; G = [tuple(Fr(float(z)) for z in r) for r in Gf]
        alt = {(1 if det3(G[a], G[b], G[c]) > 0 else -1) * (-1) ** (a + b + c) for a, b, c in itertools.combinations(range(len(G)), 3)}
        log('ThmC_k%d: reoriented triple signs (alternating oriented matroid iff {1} or {-1}): %s' % (k, sorted(alt)))
        run(G, 'ThmC_k%d' % k, phi_true=k * k)
elif MODE == 'tables':
    n, seed = int(sys.argv[3]), int(sys.argv[4]); rng = np.random.default_rng(seed); rr = random.Random(seed); mism = 0; done = 0
    while done < n:
        G = [tuple(Fr(int(x)) for x in rng.integers(-30, 31, 3)) for _ in range(5)]
        try: circ, D, tabs = setup(G)
        except AssertionError: continue
        seen = set()
        for _ in range(2000):
            h = [Fr(rr.randint(-10 ** 6, 10 ** 6)) for _ in range(5)]; seen.add(tuple(sig(D, Q, h) for Q in tabs[0][0]))
        mism += (seen != tabs[0][1]); done += 1
    log('control c5: %d random 5-sets; exact table == patterns seen under 2,000 random h: %d mismatches' % (n, mism))
elif MODE == 'p413':
    which = sys.argv[3]; R = json.load(open('p413/out/edge413_A0.json')) + json.load(open('p413/out/edge413_A1.json'))
    if which == 'zero':
        sel = []
        for k in (4, 5):
            sel += [r for r in R if r['k'] == k and r['U'] > 0 and r['phi_edge'] == r['phi_true']][:10]
    else:
        ks = (4,) if which == 'gap4' else (5, 6)
        sel = [r for r in R if r['k'] in ks and r['phi_edge'] > r['phi_true']]
    log('p413 %s: %d paths' % (which, len(sel)))
    for r in sel:
        s = samples(r['src'], r['k'])[r['n']]; G = [tuple(fx(z) for z in row) for row in s['g']]
        run(G, '%s_k%d_#%d_%s' % (r['src'], r['k'], r['n'], r['cls']), r['phi_true'], r['phi_edge'])
elif MODE == 'p408':
    k = int(sys.argv[3]); R = json.load(open('p410/out/edge410_p408_k%d.json' % k))
    if k == 6:
        D6 = {r['name']: r for r in R}
        for r in json.load(open('p410/out/edge410_p408_k6_late.json')): D6[r['name']] = r
        R = list(D6.values())
    sel = [r for r in R if r['status'] == 0 and r['phi_edge'] > r['phi_true']]; S = samples('p408', k)
    log('p408 k %d: %d gap paths (U > k^2)' % (k, len(sel)))
    for r in sel:
        n = int(r['name'].split('#')[1]); G = [tuple(fx(z) for z in row) for row in S[n]['g']]
        run(G, r['name'], r['phi_true'], r['phi_edge'])
elif MODE == 'paths':
    for spec in sys.argv[3:]:
        f, _, pv = spec.partition('='); fn, _, idx = f.partition(':'); d = json.load(open(fn))
        if 'certs' in d: d = d['certs'][int(idx or 0)]
        G = [tuple(fx(x) for x in p) for p in d['g']]
        pe = {'kill398_k6.json': 25, 'g2cert_k7.json': 33}.get(os.path.basename(fn))
        run(G, f, None if pv in ('', 'na') else int(pv), pe, 1800 if len(G) >= 16 else None)
json.dump(out, open('p414/out/om414_%s.json' % TAG, 'w'), indent=0)
