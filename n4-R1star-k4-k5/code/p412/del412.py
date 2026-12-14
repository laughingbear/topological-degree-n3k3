"""P412 (prereg 2026-12-12 14:28 PT): vertex-deletion statements (V1), (V2), (L-del) for edge-rule patterns.  OWN code; the positive
4-sets, iota and the cell cycles come from p413/edgecore.py (structure(), copied verbatim there from p410/edge410.py).
D_l(eta) = X(gamma, eta) - X(gamma \ l, eta);  D1 = max over edge-rule eta of min_l D_l (MILP, HiGHS, floating point);
D1end = the same with l in {0, n};  D2 / D2end = two adjacent vertices.  Every MILP witness is re-verified with integers
(verify(): edge rule on every cycle, D_l recomputed) and the verified value is what is reported as 'wit'.
usage (cwd math-lab/): python p412/del412.py MODE TAG [args]
  thmC TAG kmin kmax            Theorem C planar paths and all prefixes with N >= 5
  file TAG json [i0 i1 ...]     paths from a samples file (list of dicts with 'g'); optional indices
  rand TAG N n seed             random Gaussian paths
  climb TAG N seed wall_s       hill climb on (D1 - c_n, D2 - (n-2)) from random starts
  climbfrom TAG seed wall_s json [i0 ...]   POST-HOC (prereg note 14:41): the same climb started from the given paths (small moves)"""
import sys, os, json, time, math, random, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p413'))
from edgecore import det3, structure
MODE, TAG = sys.argv[1], sys.argv[2]
LOGF = open('p412/out/del412_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p412/del412.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')

def cn(n): return (n - 1) // 2            # ceil((n-2)/2)
def Hof(G, vs, pos):
    """crossing pairs of the path through the labels vs (increasing): dict S -> iota"""
    H = {}
    for i in range(1, len(vs)):
        for j in range(i + 2, len(vs)):
            S = (vs[i - 1], vs[i], vs[j - 1], vs[j])
            if S in pos: H[S] = -(1 if det3(G[S[1]], G[S[2]], G[S[3]]) > 0 else -1)
    return H
def lin(H, Hm):
    """D = X(H) - X(Hm) as dict S -> coefficient of eta_S"""
    c = dict(H)
    for S, io in Hm.items(): c[S] = c.get(S, 0) - io
    return {S: v for S, v in c.items() if v != 0}

def ldel(G, pos):
    """(L-del): returns (#cases, #violations, histogram of per-arc types)"""
    N = len(G); n = N - 1; full = list(range(N)); bad = 0; cases = 0; hist = {}
    def io(S): return -(1 if det3(G[S[1]], G[S[2]], G[S[3]]) > 0 else -1)
    for l in range(1, n):
        for j in list(range(1, l - 1)) + list(range(l + 3, n + 1)):      # arcs j with all three pairs valid
            dom = (j - 1, j)
            S1 = tuple(sorted(dom + (l - 1, l))); S2 = tuple(sorted(dom + (l, l + 1))); S3 = tuple(sorted(dom + (l - 1, l + 1)))
            cr = tuple(S in pos for S in (S1, S2, S3)); cases += 1; hist[cr] = hist.get(cr, 0) + 1
            if sum(cr) == 3: bad += 1
            if cr[0] and cr[1] and io(S1) != -io(S2): bad += 1
            if cr[0] and cr[2] and io(S1) != io(S3): bad += 1
            if cr[1] and cr[2] and io(S2) != io(S3): bad += 1
    return cases, bad, hist

def solve(pos, cycles, Ds, tlim=120):
    """max over edge-rule eta of min over the linear forms Ds (dict S -> coeff of eta).  Returns (value, eta dict, status)"""
    Ss = list(pos); ix = {S: q for q, S in enumerate(Ss)}; nS = len(Ss)
    cyc = [c for c in cycles if len(c) >= 4]; nC = sum(len(c) for c in cyc); nv = nS + nC + 1; T = nv - 1
    A = lil_matrix((2 * nC + len(cyc) + len(Ds), nv)); lo = []; hi = []; r = 0; off = nS
    for c in cyc:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1
            A[r, off + t] = 1; A[r, a] = 1; A[r, b] = -1; lo.append(0); hi.append(np.inf); r += 1
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(2); r += 1; off += m
    for D in Ds:                       # t <= sum c_S (2 y_S - 1)   <=>   t - 2 sum c_S y_S <= - sum c_S
        A[r, T] = 1
        for S, v in D.items(): A[r, ix[S]] = -2 * v
        lo.append(-np.inf); hi.append(-sum(D.values())); r += 1
    cobj = np.zeros(nv); cobj[T] = -1
    integ = np.ones(nv); integ[T] = 0
    lb = np.zeros(nv); ub = np.ones(nv); lb[T] = -1000; ub[T] = 1000
    res = milp(cobj, constraints=LinearConstraint(A.tocsr(), np.array(lo), np.array(hi)), integrality=integ, bounds=Bounds(lb, ub),
               options=dict(time_limit=tlim, mip_rel_gap=0))
    if res.x is None: return None, None, res.status
    eta = {S: (1 if res.x[ix[S]] > 0.5 else -1) for S in Ss}
    return -res.fun, eta, res.status

def verify(cycles, Ds, eta):
    """integer check: edge rule on every cycle; returns (ok, [D_l values])"""
    ok = all(sum(eta[c[t]] != eta[c[(t + 1) % len(c)]] for t in range(len(c))) <= 2 for c in cycles)
    return ok, [sum(v * eta[S] for S, v in D.items()) for D in Ds]

def analyse(G, name, quick=False, extra=''):
    t0 = time.time(); N = len(G); n = N - 1
    pos, H, cycles = structure(G); full = list(range(N))
    D1s = [lin(H, Hof(G, full[:l] + full[l + 1:], pos)) for l in range(N)]
    D2s = [lin(H, Hof(G, full[:l] + full[l + 2:], pos)) for l in range(N - 1)]
    out = dict(name=name, N=N, U=len(H), npos=len(pos))
    for key, Ds, bud in (('D1', D1s, cn(n)), ('D2', D2s, n - 2), ('D1end', [D1s[0], D1s[-1]], cn(n)), ('D2end', [D2s[0], D2s[-1]], n - 2)):
        if quick and key.endswith('end'): continue
        if not pos: out[key] = 0; out[key + '_all'] = [0] * len(Ds); out[key + '_st'] = 0; continue
        val, eta, st = solve(pos, cycles, Ds)
        if eta is None: out[key] = None; out[key + '_st'] = int(st); continue
        ok, vals = verify(cycles, Ds, eta); assert ok, 'witness violates the edge rule'
        assert abs(val - min(vals)) < 1e-6, (val, vals)
        out[key] = min(vals); out[key + '_all'] = vals; out[key + '_st'] = int(st); out[key + '_bud'] = bud
        if min(vals) > bud: out[key + '_eta'] = {','.join(map(str, S)): e for S, e in eta.items()}
    if not quick:
        cases, bad, hist = ldel(G, pos); out['ldel_cases'] = cases; out['ldel_bad'] = bad
        out['ldel_hist'] = {''.join('1' if x else '0' for x in k): v for k, v in hist.items()}
    if not quick: log('%s: N %d n %d U %d pos %d | D1 %s (c_n %d) all %s | D2 %s (n-2 %d) all %s | D1end %s D2end %s | L-del bad %s of %s | status %s %s | %.1f s'
        % (name, N, n, len(H), len(pos), out.get('D1'), cn(n), out.get('D1_all'), out.get('D2'), n - 2, out.get('D2_all'),
           out.get('D1end'), out.get('D2end'), out.get('ldel_bad'), out.get('ldel_cases'),
           [out.get(k + '_st') for k in ('D1', 'D2', 'D1end', 'D2end')], extra, time.time() - t0))
    return out

def frG(g): return [tuple(Fr(float.fromhex(z)) if isinstance(z, str) and 'x' in z else (Fr(z) if isinstance(z, str) else Fr(float(z))) for z in row) for row in g]
def thmC(k):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    P = C[[1 + l for l in range(V - 1)]]; Gf = P @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]
    return [tuple(Fr(float(z)) for z in r) for r in Gf]

out = []
if MODE == 'thmC':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        G = thmC(k)
        for N in range(5, len(G) + 1): out.append(analyse(G[:N], 'ThmC_k%d_prefix%d' % (k, N)))
elif MODE == 'file':
    S = json.load(open(sys.argv[3])); idx = list(map(int, sys.argv[4:])) or range(len(S))
    for q in idx:
        d = S[q]
        if 'certs' in d: d = d['certs'][0]
        out.append(analyse(frG(d['g']), '%s#%d' % (os.path.basename(sys.argv[3]), q)))
elif MODE == 'rand':
    N, cnt, seed = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); rng = np.random.default_rng(seed)
    for q in range(cnt):
        Gf = rng.normal(size=(N, 3)); Gf /= np.linalg.norm(Gf, axis=1)[:, None]
        r = analyse([tuple(Fr(float(z)) for z in row) for row in Gf], 'rand_N%d_#%d' % (N, q)); r['g'] = [[float(z).hex() for z in row] for row in Gf]; out.append(r)
elif MODE == 'climb':
    N, seed, wall = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]); rng = np.random.default_rng(seed); n = N - 1; t0 = time.time()
    def score(Gf):
        try: r = analyse([tuple(Fr(float(z)) for z in row) for row in Gf], 'climb', quick=True)
        except AssertionError as e: return None, None
        if r.get('D1') is None or r.get('D2') is None: return None, None
        return ((r['D2'] - (n - 2), r['D1'] - cn(n), r['U']) if os.environ.get('CLIMB_OBJ') == 'D2' else (r['D1'] - cn(n), r['D2'] - (n - 2), r['U'])), r
    best_all = None; steps = 0; restarts = 0
    while time.time() - t0 < wall:
        Gf = rng.normal(size=(N, 3)); Gf /= np.linalg.norm(Gf, axis=1)[:, None]; sc, r = score(Gf)
        if sc is None: continue
        restarts += 1; stall = 0
        while time.time() - t0 < wall and stall < 60:
            G2 = Gf.copy(); m = rng.integers(1, 3)
            for v in rng.choice(N, size=m, replace=False): G2[v] += rng.normal(size=3) * rng.choice([0.05, 0.2, 0.6])
            G2 /= np.linalg.norm(G2, axis=1)[:, None]; s2, r2 = score(G2); steps += 1
            if s2 is None: continue
            if s2 >= sc:
                stall = 0 if s2 > sc else stall + 1; Gf, sc, r = G2, s2, r2
            else: stall += 1
            if best_all is None or sc > best_all[0]:
                best_all = (sc, r, Gf.copy()); log('BEST (obj %s) %s at step %d restart %d (%.0f s)' % (os.environ.get('CLIMB_OBJ', 'D1'), sc, steps, restarts, time.time() - t0))
                rr = dict(r); rr['g'] = [[float(z).hex() for z in row] for row in Gf]; out.append(rr)
                json.dump(out, open('p412/out/del412_%s.json' % TAG, 'w'), indent=0)
    log('climb N %d seed %d: %d steps, %d restarts, best (D1 - c_n, D2 - (n-2), U) = %s' % (N, seed, steps, restarts, best_all[0] if best_all else None))
elif MODE == 'climbfrom':
    seed, wall = int(sys.argv[3]), float(sys.argv[4]); rng = np.random.default_rng(seed); S = json.load(open(sys.argv[5])); idx = list(map(int, sys.argv[6:])) or list(range(len(S))); t0 = time.time()
    def score(Gf):
        n = len(Gf) - 1
        try: r = analyse([tuple(Fr(float(z)) for z in row) for row in Gf], 'climb', quick=True)
        except AssertionError as e: return None, None
        if r.get('D1') is None or r.get('D2') is None or 'D1_bud' not in r: return None, None
        return ((r['D2'] - (n - 2), r['D1'] - cn(n), r['U']) if os.environ.get('CLIMB_OBJ') == 'D2' else (r['D1'] - cn(n), r['D2'] - (n - 2), r['U'])), r
    best_all = None; steps = 0; restarts = 0
    while time.time() - t0 < wall:
        q = int(rng.choice(idx)); Gf = np.array([[float.fromhex(z) for z in row] for row in S[q]['g']]); N = len(Gf); sc, r = score(Gf)
        if sc is None: continue
        restarts += 1; stall = 0
        while time.time() - t0 < wall and stall < 40:
            G2 = Gf.copy(); m = rng.integers(1, 3)
            for v in rng.choice(N, size=m, replace=False): G2[v] += rng.normal(size=3) * rng.choice([0.01, 0.05, 0.2])
            G2 /= np.linalg.norm(G2, axis=1)[:, None]; s2, r2 = score(G2); steps += 1
            if s2 is None: continue
            if s2 >= sc:
                stall = 0 if s2 > sc else stall + 1; Gf, sc, r = G2, s2, r2
            else: stall += 1
            if best_all is None or sc > best_all[0] or sc[0] > 0 or sc[1] > 0:
                if best_all is None or sc > best_all[0]: best_all = (sc, r, Gf.copy())
                log('BEST (obj %s) %s from start #%d at step %d restart %d (%.0f s)' % (os.environ.get('CLIMB_OBJ', 'D1'), sc, q, steps, restarts, time.time() - t0))
                rr = dict(r); rr['g'] = [[float(z).hex() for z in row] for row in Gf]; rr['start'] = q; out.append(rr)
                json.dump(out, open('p412/out/del412_%s.json' % TAG, 'w'), indent=0)
                if sc[0] > 0 or sc[1] > 0: break
    log('climbfrom seed %d: %d steps, %d restarts, best (D1 - c_n, D2 - (n-2), U) = %s' % (seed, steps, restarts, best_all[0] if best_all else None))
if not MODE.startswith('climb'):
    v1 = [r for r in out if r.get('D1') is not None and r['D1'] > r.get('D1_bud', 10 ** 9)]; v2 = [r for r in out if r.get('D2') is not None and r['D2'] > r.get('D2_bud', 10 ** 9)]
    e1 = [r for r in out if r.get('D1end') is not None and r['D1end'] > cn(r['N'] - 1)]
    log('SUMMARY %s: %d paths | (V1) violated on %d %s | (V2) violated on %d %s | end-only D1end > c_n on %d | L-del bad total %d of %d | not optimal %d'
        % (TAG, len(out), len(v1), [r['name'] for r in v1][:12], len(v2), [r['name'] for r in v2][:12], len(e1),
           sum(r.get('ldel_bad', 0) for r in out), sum(r.get('ldel_cases', 0) for r in out),
           sum(any(r.get(k + '_st') not in (0, None) for k in ('D1', 'D2', 'D1end', 'D2end')) for r in out)))
json.dump(out, open('p412/out/del412_%s.json' % TAG, 'w'), indent=0)
