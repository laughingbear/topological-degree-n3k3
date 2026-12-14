"""P418: independent spot check of Fable's P417 (prereg 18:39 PT).  usage: python p418/spot418.py PART   (cwd work/)  PART = a | b | c"""
import sys, os, json, re, math, itertools, time, glob
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
sys.path.insert(0, os.path.join(os.getcwd(), 'p413'))
from edgecore import structure, det3
PART = sys.argv[1]
L = open('p418/out/spot418_%s.log' % PART, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p418/spot418.py %s   (cwd work/)' % PART)

def changes(seq):
    return sum(seq[i] != seq[(i + 1) % len(seq)] for i in range(len(seq))) if len(seq) > 1 else 0

if PART == 'a':
    bad = 0; tot = 0
    for n in range(1, 15):
        for bits in range(1 << n):
            e = [1 if (bits >> i) & 1 else -1 for i in range(n)]
            lhs = changes(e) <= 2
            rhs = all(abs(e[p] - e[q] + e[r] - e[s]) <= 2 for p, q, r, s in itertools.combinations(range(n), 4))
            tot += 1; bad += lhs != rhs
    log('(a) Lemma 1: %d cyclic sequences of length 1..14, mismatches %d' % (tot, bad))

def fx(z):
    if isinstance(z, str):
        return Fr(float.fromhex(z)) if 'x' in z else Fr(z)
    return Fr(z)
def rows_of(pos, cycles):
    idx = {S: i for i, S in enumerate(sorted(pos))}; R = []
    for c in cycles:
        if len(c) < 4: continue
        for p, q, r, s in itertools.combinations(range(len(c)), 4):
            a = {}
            for S, w in ((c[p], 1), (c[q], -1), (c[r], 1), (c[s], -1)): a[idx[S]] = a.get(idx[S], 0) + w
            R.append(a); R.append({j: -w for j, w in a.items()})
    return idx, R
def lp_bound(G):
    pos, H, cycles = structure(G); idx, R = rows_of(pos, cycles); n = len(idx)
    c = np.zeros(n)
    for S, io in H.items(): c[idx[S]] = io
    if not R:
        return Fr(len(H)), len(H), 0.0, len(cycles)
    A = np.zeros((len(R), n))
    for r, a in enumerate(R):
        for j, w in a.items(): A[r, j] = w
    res = linprog(-c, A_ub=A, b_ub=2 * np.ones(len(R)), bounds=[(-1, 1)] * n, method='highs')
    assert res.status == 0, res.message
    y = [max(Fr(-float(v)).limit_denominator(1000), Fr(0)) for v in res.ineqlin.marginals]
    resid = [Fr(int(c[j])) for j in range(n)]
    for r, a in enumerate(R):
        if y[r]:
            for j, w in a.items(): resid[j] -= y[r] * w
    bound = 2 * sum(y) + sum(abs(x) for x in resid)
    return bound, len(H), -res.fun, len(cycles)
def parity_floor(b, U):
    v = math.floor(b)
    while (v - U) % 2: v -= 1
    return v
def thmC(k):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    Gf = C[1:] @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]; return [tuple(Fr(float(z)) for z in r) for r in Gf]
def loadg(fn):
    d = json.load(open(fn))
    if 'certs' in d: d = d['certs'][0]
    return [tuple(fx(x) for x in p) for p in d['g']]

if PART == 'b':
    INP = 'p406/ref15/referee-batch15-2026-12-12/inputs/'
    for k in range(3, 7):
        t0 = time.time(); b, U, f, nc = lp_bound(thmC(k))
        log('ThmC k %d: U %d, LP float %.4f, certified bound %s, k^2 %d | %.1f s' % (k, U, f, b, k * k, time.time() - t0))
    for n, rec in enumerate(json.load(open('p416/out/kill416_candidates.json'))):
        G = [tuple(Fr(int(x)) for x in row) for row in rec['g']]; b, U, f, nc = lp_bound(G)
        log('kill416 cand %d: U %d, LP float %.4f, certified bound %s (P417: 13)' % (n, U, f, b))
    for name, fn, claim in (('K6', 'kill398_k6', '25'), ('game2_k7', 'g2cert_k7', '33'), ('game2_k8', 'g2cert_k8', '137/3')):
        t0 = time.time(); G = loadg(INP + fn + '.json'); k = (len(G) - 2) // 2; b, U, f, nc = lp_bound(G)
        log('%s: k %d U %d cells %d, LP float %.4f, certified bound %s (P417: %s), with parity %d, k^2 %d | %.0f s' % (name, k, U, nc, f, b, claim, parity_floor(b, U), k * k, time.time() - t0))
    # stored exact Phi_true, if parseable
    exact = {}
    for fn in glob.glob('p408/out/exact407_k*_sh*.json') + glob.glob('p408/final/exact407_k*_final.json'):
        try:
            d = json.load(open(fn)); recs = d if isinstance(d, list) else d.get('results', d.get('paths', []))
            for r in recs:
                if isinstance(r, dict) and 'phi' in r and r.get('exact', True) and ('idx' in r or 'n' in r or 'i' in r):
                    kk = r.get('k'); ii = r.get('idx', r.get('n', r.get('i'))); exact[(kk, ii)] = r['phi']
        except Exception as e:
            log('  could not parse', fn, repr(e)[:80])
    log('stored exact Phi_true records parsed: %d' % len(exact))
    for k in (4, 5):
        S = json.load(open('p408/out/samples408_k%d.json' % k)); worst = None; below = 0; ncmp = 0; t0 = time.time(); vals = []
        for i, s in enumerate(S):
            G = [tuple(fx(z) for z in row) for row in s['g']]; b, U, f, nc = lp_bound(G); vals.append(b - k * k)
            if worst is None or b - k * k > worst[0]: worst = (b - k * k, i, U)
            if (k, i) in exact:
                ncmp += 1; below += b < exact[(k, i)]
        log('P408 k %d: %d paths, max certified bound - k^2 = %s (path #%d, U %d); bound < stored exact Phi_true on %d of %d compared | %.0f s'
            % (k, len(S), worst[0], worst[1], worst[2], below, ncmp, time.time() - t0))
        log('   histogram of (bound - k^2): ' + str(sorted({str(v): vals.count(v) for v in set(vals)}.items(), key=lambda t: -Fr(t[0]))[:12]))

if PART == 'c':
    F = 'p418/fable/out/'
    rv = open(F + 'Rend_violators417.log').read()
    for N, budget in ((9, 6), (10, 7)):
        blk = re.search(r'R-end violator N %d:.*?chi = ([+-]+)' % N, rv, re.S).group(0)
        chi = re.search(r'chi = ([+-]+)', blk).group(1)
        pairs = re.findall(r'\((\d+), (\d+)\)([+-])', blk.split('crossing pairs:')[1].split(';')[0])
        mneg = {(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', blk.split('m = -1 in the witness:')[1].split('\n')[0])}
        txt = open(F + 'realise_Rend_violator_N%d.log' % N).read()
        g = json.loads(re.search(r'g \(hex floats\):\n(\[\[.*?\]\])', txt, re.S).group(1))
        G = [tuple(Fr(float.fromhex(z)) for z in p) for p in g]; assert len(G) == N
        mychi = ''.join('+' if det3(G[a], G[b], G[c]) > 0 else '-' for a, b, c in itertools.combinations(range(N), 3))
        log('N %d: (i) chirotope of the realisation equals the logged string: %s (len %d)' % (N, mychi == chi, len(chi)))
        pos, H, cycles = structure(G)
        myH = {(S[1], S[3]): ('+' if io > 0 else '-') for S, io in H.items()}
        logH = {(int(a), int(b)): s for a, b, s in pairs}
        log('N %d: (ii) crossing pairs equal: %s; iota signs equal: %s; U %d; positive 4-sets %d; cells %d'
            % (N, set(myH) == set(logH), myH == logH, len(H), len(pos), len(cycles)))
        idx, R = rows_of(pos, cycles); n = len(idx)
        lo = -np.ones(n); hi = np.ones(n)
        for S, io in H.items():
            m = -1 if (S[1], S[3]) in mneg else 1; lo[idx[S]] = hi[idx[S]] = io * m
        A = np.zeros((len(R), n))
        for r, a in enumerate(R):
            for j, w in a.items(): A[r, j] = w
        # eta = 2x - 1, x binary
        res = milp(np.zeros(n), constraints=LinearConstraint(2 * A, -np.inf, 2 + A.sum(axis=1)), integrality=np.ones(n),
                   bounds=Bounds((lo + 1) / 2, (hi + 1) / 2))
        ok = res.status == 0
        if ok:
            eta = {S: int(round(2 * res.x[idx[S]] - 1)) for S in pos}
            maxch = max(changes([eta[S] for S in c]) for c in cycles)
            fixed_ok = all(eta[S] == H[S] * (-1 if (S[1], S[3]) in mneg else 1) for S in H)
            m = {(S[1], S[3]): H[S] * eta[S] for S in H}
            A_ = sum(v for (i, j), v in m.items() if i in (1, 2)); Z_ = sum(v for (i, j), v in m.items() if j in (N - 2, N - 1))
            X = sum(m.values())
            log('N %d: (iii) edge-rule eta with the logged m exists: True; max sign changes over %d cells (direct count) %d; fixed values kept %s'
                % (N, len(cycles), maxch, fixed_ok))
            log('N %d: (iv) A = %d, Z = %d, X = %d, budget n - 2 = %d -> R-end violated: %s' % (N, A_, Z_, X, budget, min(A_, Z_) > budget))
        else:
            log('N %d: (iii) NO edge-rule extension found (milp status %d)' % (N, res.status))

if PART == 'd':
    for k in (4, 5):
        S = json.load(open('p408/out/samples408_k%d.json' % k))
        E = {int(r['name'].split('#')[1]): r for r in json.load(open('p410/out/edge410_p408_k%d.json' % k)) if r.get('status') == 0}
        below = eq = ncmp = 0; best = None; gaps = []
        for i, s_ in enumerate(S):
            G = [tuple(fx(z) for z in row) for row in s_['g']]; b, U, f, nc = lp_bound(G)
            v = min(Fr(U), b) - k * k
            if best is None or v > best[0]: best = (v, i, U)
            if i in E:
                pe = E[i]['phi_edge']; ncmp += 1; below += b < pe; eq += parity_floor(b, U) == pe; gaps.append(parity_floor(b, U) - pe)
        log('P408 k %d: max min(U, bound) - k^2 = %s (path #%d, U %d) | vs P410 Phi_edge (solved optima, U > k^2 paths): compared %d, bound < Phi_edge on %d, parity-floored bound = Phi_edge on %d, gaps %s'
            % (k, best[0], best[1], best[2], ncmp, below, eq, sorted({g: gaps.count(g) for g in set(gaps)}.items())))
log('done')
