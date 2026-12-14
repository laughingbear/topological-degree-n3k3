"""P410 (prereg 2026-12-12 11:21 PT): the integer edge-rule relaxation Phi_edge (Addendum 29 (D4), section 7), own code.
Planar form: a 4-set S is POSITIVE if its four vectors have a strictly positive dependence (= a facet of the Gale polytope; the crossing
pairs are the positive 4-sets of the form {i-1, i, j-1, j}).  A 6-set T is a codimension-2 face iff it contains a positive 4-set (then it
has a strictly positive dependence); its positive 4-subsets S form one cycle (edges T \\ S on the labels of T).  Rule: a pattern eta on the
positive 4-sets changes sign at most twice around every such cycle (necessary for realisability: eta_S = sign(alpha_S . h)).
Phi_edge = max sum over crossing pairs of iota * eta, a MILP (HiGHS, gap 0; NOT an exact certificate).
usage: python p410/edge410.py MODE TAG [args]      (cwd work/)
  MODE paths  TAG file[:index] ...       test paths (json with 'g' or 'certs')
  MODE thmC   TAG kmin kmax              Theorem C planar paths (control c2)
  MODE rand3  TAG n seed                 random k = 3 paths (control c3)
  MODE p408   TAG k                      all P408 paths of size k with U > k^2 (Phi_true from p408/out/exact407_*)"""
import sys, os, json, time, itertools, math, random, glob
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
MODE, TAG = sys.argv[1], sys.argv[2]
LOGF = open('p410/out/edge410_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p410/edge410.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)')
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def to_fr(x): return Fr(x) if isinstance(x, str) else Fr(float(x))

def structure(G):
    N = len(G); pos = {}
    for S in itertools.combinations(range(N), 4):
        a, b, c, d = (G[x] for x in S)
        dep = (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
        assert all(x != 0 for x in dep), 'non-generic 4-set %s' % (S,)
        if all(x > 0 for x in dep) or all(x < 0 for x in dep):
            sg = 1 if dep[0] > 0 else -1; pos[S] = tuple(sg * x for x in dep)     # alpha_S > 0
    H = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            S = (i - 1, i, j - 1, j)
            if S in pos:
                a, b, c, d = (G[x] for x in S); H[S] = -(1 if det3(b, c, d) > 0 else -1)   # iota = -sigma
    cycles = []
    for T in itertools.combinations(range(N), 6):
        subs = [S for S in itertools.combinations(T, 4) if S in pos]
        if not subs: continue
        edges = {S: tuple(sorted(set(T) - set(S))) for S in subs}
        adj = {}
        for S, e in edges.items():
            for v in e: adj.setdefault(v, []).append(S)
        assert all(len(x) == 2 for x in adj.values()), 'not 2-regular at T = %s' % (T,)
        order = [subs[0]]; cur = edges[subs[0]][1]; used = {subs[0]}
        while len(order) < len(subs):
            nx = [S for S in adj[cur] if S not in used]; assert nx, 'more than one cycle at T = %s' % (T,)
            S = nx[0]; used.add(S); order.append(S); e = edges[S]; cur = e[0] if e[1] == cur else e[1]
        assert cur == edges[subs[0]][0], 'not closed'
        cycles.append(order)
    return pos, H, cycles

def realised_ok(G, pos, cycles, ntest, rng):
    """control c1: random generic heights -> eta_S = sign(alpha_S . h_S); every cycle has <= 2 sign changes"""
    bad = 0
    for _ in range(ntest):
        h = [Fr(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6) for _ in range(len(G))]
        eta = {}
        for S, al in pos.items():
            v = sum(c * h[l] for c, l in zip(al, S)); assert v != 0; eta[S] = 1 if v > 0 else -1
        for cyc in cycles:
            ch = sum(eta[cyc[t]] != eta[cyc[(t + 1) % len(cyc)]] for t in range(len(cyc)))
            if ch > 2: bad += 1; break
    return bad

TLIM = float(os.environ.get('EDGE_TLIM', '600'))
def phi_edge(pos, H, cycles, tlim=None):
    tlim = TLIM if tlim is None else tlim
    Ss = list(pos); ix = {S: n for n, S in enumerate(Ss)}; nS = len(Ss)
    if nS == 0: return 0, 0, None          # no positive 4-set: no variable, Phi_edge = 0 (fix 11:33)
    cyc = [c for c in cycles if len(c) >= 4]
    nC = sum(len(c) for c in cyc); nv = nS + nC
    A = lil_matrix((2 * nC + len(cyc), nv)); lo = []; hi = []; r = 0; off = nS
    for c in cyc:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1
            A[r, off + t] = 1; A[r, a] = 1; A[r, b] = -1; lo.append(0); hi.append(np.inf); r += 1
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(2); r += 1; off += m
    cobj = np.zeros(nv)
    for S, io in H.items(): cobj[ix[S]] = -2 * io            # maximise sum io (2y - 1)
    res = milp(cobj, constraints=LinearConstraint(A.tocsr(), np.array(lo), np.array(hi)),
               integrality=np.ones(nv), bounds=Bounds(np.zeros(nv), np.ones(nv)), options=dict(time_limit=tlim, mip_rel_gap=0))
    const = sum(H.values()); db = getattr(res, 'mip_dual_bound', None)
    ub = (-db - const) if db is not None else None      # dual bound of the minimisation -> upper bound on Phi_edge
    if res.x is None: return None, res.status, ub
    val = -res.fun - const
    return int(round(val)), res.status, ub

def run(G, name, extra=''):
    t0 = time.time(); N = len(G); k = (N - 2) // 2
    pos, H, cycles = structure(G); U = len(H)
    bad = realised_ok(G, pos, cycles, 200, random.Random(410))
    val, st, bd = phi_edge(pos, H, cycles)
    log('%s: k %d N %d | U %d (U - k^2 %+d) | positive 4-sets %d, cycles %d (len>=4: %d) | control c1 (200 random h) violations %d | '
        'Phi_edge %s (MILP status %s%s; dual upper bound %s) -> Phi_edge - k^2 = %s %s | %.0f s'
        % (name, k, N, U, U - k * k, len(pos), len(cycles), sum(len(c) >= 4 for c in cycles), bad, val, st,
           '' if st == 0 else ', NOT optimal: value is only a feasible lower bound', ('%.2f' % bd) if bd is not None else 'n/a', (val - k * k) if val is not None else '?', extra, time.time() - t0))
    return dict(name=name, k=k, U=U, npos=len(pos), ncyc=len(cycles), c1_bad=bad, phi_edge=val, status=int(st), ub=bd)

out = []
if MODE == 'paths':
    for spec in sys.argv[3:]:
        fn, _, idx = spec.partition(':'); d = json.load(open(fn))
        if 'certs' in d: d = d['certs'][int(idx or 0)]
        G = [tuple(to_fr(x) for x in p) for p in d['g']]
        out.append(run(G, spec))
elif MODE == 'thmC':
    for k in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
        M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
        if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
        P = C[[1 + l for l in range(V - 1)]]; Gf = P @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]
        out.append(run([tuple(Fr(float(z)) for z in r) for r in Gf], 'ThmC_k%d' % k))
elif MODE == 'rand3':
    n, seed = int(sys.argv[3]), int(sys.argv[4]); rng = np.random.default_rng(seed); mx = -99; cnt = 0
    while cnt < n:
        Gf = rng.normal(size=(8, 3))
        try: r = run([tuple(Fr(float(z)) for z in row) for row in Gf], 'rand3_%d' % cnt)
        except AssertionError: continue
        out.append(r); cnt += 1; mx = max(mx, r['phi_edge'])
    log('rand3: %d paths, max Phi_edge %d (Theorem 29.6: <= 9)' % (n, mx))
elif MODE == 'p408idx':
    k = int(sys.argv[3]); K2 = k * k; S = json.load(open('p408/out/samples408_k%d.json' % k)); ex = {}
    for f in glob.glob('p408/out/exact407_k%d_sh*.json' % k):
        for r in json.load(open(f)): ex[r['n']] = r
    for n in map(int, sys.argv[4:]):
        G = [tuple(Fr(float.fromhex(z)) for z in row) for row in S[n]['g']]
        r = run(G, 'p408_k%d_#%d' % (k, n), extra='(Phi_true %s)' % ex[n].get('phi')); r['phi_true'] = ex[n].get('phi'); out.append(r)
elif MODE == 'p408':
    k = int(sys.argv[3]); K2 = k * k; S = json.load(open('p408/out/samples408_k%d.json' % k)); ex = {}
    for f in glob.glob('p408/out/exact407_k%d_sh*.json' % k):
        for r in json.load(open(f)): ex[r['n']] = r
    for n, s in enumerate(S):
        r0 = ex.get(n)
        if r0 is None or r0['U'] <= K2: continue
        G = [tuple(Fr(float.fromhex(z)) for z in row) for row in s['g']]
        r = run(G, 'p408_k%d_#%d' % (k, n), extra='(Phi_true %s)' % r0.get('phi')); r['phi_true'] = r0.get('phi'); out.append(r)
    good = [r for r in out if r['phi_edge'] is not None]
    log('p408 k %d: %d paths with U > k^2; Phi_edge > k^2 on %d; max Phi_edge - k^2 = %s; Phi_edge - Phi_true: %s'
        % (k, len(out), sum(r['phi_edge'] > K2 for r in good), max(r['phi_edge'] - K2 for r in good),
           sorted({r['phi_edge'] - r['phi_true'] for r in good if r['phi_true'] is not None})))
json.dump(out, open('p410/out/edge410_%s.json' % TAG, 'w'), indent=0)
