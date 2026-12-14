"""P420 part B (prereg 2026-12-12 19:46 PT): climbs on real integer paths scored by the gadget-packing bound U - 2 nu, kill test of (P_pack). Copied from p419/h419.py; score and violation test changed.  Own code; cells from p413/edgecore.
LP: eta in [-1,1] on positive 4-sets, |eta_p - eta_q + eta_r - eta_s| <= 2 for p<q<r<s in each cell's cyclic order; maximise X = sum iota*eta.
Resumable: append-only JSONL results (fsync per line); atomic state file every 30 s; rerun with the same TAG to resume.
usage (cwd work/): python p420/h420.py TAG K SEED HOURS START [STALE]    START = rand | samples"""
import sys, os, json, time, math, itertools, signal
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p413'))
from edgecore import structure, phi_edge
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
TAG, K, SEED, HOURS, START = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
STALE = int(sys.argv[6]) if len(sys.argv) > 6 else 600
N = 2 * K + 2; K2 = K * K; R = 10 ** 6; OUT = 'p420/out'; STATE = '%s/state_%s.json' % (OUT, TAG)
LOGF = open('%s/h420_%s.log' % (OUT, TAG), 'a')
def log(*a):
    s = time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush(); os.fsync(LOGF.fileno())
RES = open('%s/h420_%s_results.jsonl' % (OUT, TAG), 'a')
def emit(kind, **d):
    d['kind'] = kind; d['t'] = time.strftime('%H:%M:%S'); RES.write(json.dumps(d) + '\n'); RES.flush(); os.fsync(RES.fileno())
log('# command: python p420/h420.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)   pid %d' % os.getpid())
stop = {'now': False}
signal.signal(signal.SIGTERM, lambda *a: stop.__setitem__('now', True))

def build(g):
    try: pos, H, cycles = structure([tuple(r) for r in g])
    except AssertionError: return None
    keys = sorted(pos); idx = {S: i for i, S in enumerate(keys)}; rows = []; cols = []; vals = []; nr = 0; Rl = []
    for c in cycles:
        if len(c) < 4: continue
        for p, q, r_, s in itertools.combinations(range(len(c)), 4):
            a = {}
            for S, w in ((c[p], 1), (c[q], -1), (c[r_], 1), (c[s], -1)): a[idx[S]] = a.get(idx[S], 0) + w
            for sg in (1, -1):
                for j, w in a.items(): rows.append(nr); cols.append(j); vals.append(sg * w)
                Rl.append({j: sg * w for j, w in a.items()}); nr += 1
    c = np.zeros(len(keys))
    for S, io in H.items(): c[idx[S]] = io
    return pos, H, cycles, keys, idx, Rl, (csr_matrix((vals, (rows, cols)), shape=(nr, len(keys))) if nr else None), c
def lpval(B):
    pos, H, cycles, keys, idx, Rl, A, c = B
    if A is None or len(H) <= K2: return float(len(H)) if A is None else None, None   # trivial: X <= U <= k^2 (LP not needed)
    res = linprog(-c, A_ub=A, b_ub=2 * np.ones(A.shape[0]), bounds=[(-1, 1)] * len(keys), method='highs')
    if res.status != 0: return None, None
    return -res.fun, res
def exact_cert(B, res):          # Lemma 2 upper bound, exact
    pos, H, cycles, keys, idx, Rl, A, c = B
    y = [max(Fr(-float(v)).limit_denominator(1000), Fr(0)) for v in res.ineqlin.marginals]
    resid = [Fr(int(x)) for x in c]
    for r, a in enumerate(Rl):
        if y[r]:
            for j, w in a.items(): resid[j] -= y[r] * w
    return 2 * sum(y) + sum(abs(x) for x in resid)
def exact_primal(B, res):        # a rational point of Q and its exact X
    pos, H, cycles, keys, idx, Rl, A, c = B
    x = [min(max(Fr(float(v)).limit_denominator(10 ** 6), Fr(-1)), Fr(1)) for v in res.x]
    mx = max([abs(sum(w * x[j] for j, w in a.items())) for a in Rl] + [Fr(0)])
    t = Fr(1) if mx <= 2 else Fr(2) / mx
    x = [t * v for v in x]
    assert all(sum(w * x[j] for j, w in a.items()) <= 2 for a in Rl) and all(-1 <= v <= 1 for v in x)
    return sum(int(c[j]) * x[j] for j in range(len(keys)))
def violation(g, B, val, res):
    st['viol'] += 1; Xe = exact_primal(B, res); cert = exact_cert(B, res)
    pos, H, cycles = B[0], B[1], B[2]
    verified = Xe > K2
    log('*** LP value %.6f > k^2 %d (U %d); exact rational point X = %s (verified violation: %s); certified upper bound %s' % (val, K2, len(H), Xe, verified, cert))
    pe = None
    if verified:
        pe, pst, pub = phi_edge(pos, H, cycles, 600); log('    Phi_edge = %s (status %s)' % (pe, pst))
    emit('VIOLATION_CANDIDATE' if verified else 'lp_float_only', U=len(H), lp=val, X_exact=str(Xe), cert=str(cert), phi_edge=pe, g=g)


sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
import lib420
def pack_of(B):
    pos, H, cycles = B[0], B[1], B[2]
    cells = [(None, c) for c in cycles]; R = lib420.rows_of(cells)
    nu, chosen, ng = lib420.packing(H, cells, R); return nu
def rng_state(r): return r.bit_generator.state
st = {'steps': 0, 'elapsed': 0.0, 'best': None, 'viol': 0, 'extra': {}}
rng = np.random.default_rng(SEED)
if os.path.exists(STATE):
    st = json.load(open(STATE)); rng.bit_generator.state = st['rng']; log('resumed from state: steps %d, elapsed %.0f s' % (st['steps'], st['elapsed']))
def save_state(s):
    tmp = STATE + '.tmp'; json.dump(s, open(tmp, 'w')); os.replace(tmp, STATE)
t_start = time.time(); el0 = st['elapsed']
def elapsed(): return el0 + time.time() - t_start
budget = HOURS * 3600
samples = []
if START == 'samples':
    for src in ('p408', 'p407'):
        fn = '%s/out/samples%s_k%d.json' % (src, src[1:], K)
        if os.path.exists(fn):
            for s in json.load(open(fn)): samples.append([[int(round(float.fromhex(z) * R)) if isinstance(z, str) and 'x' in z else int(round(float(z) * R)) for z in row] for row in s['g']])
    log('start paths: %d sample paths' % len(samples))
ex = st['extra']; restarts = ex.get('restarts', 0); cur = ex.get('cur'); cur_sc = tuple(ex['cur_sc']) if ex.get('cur_sc') else None
stale = ex.get('stale', 0); eqU = ex.get('eqU', {}); nlp = ex.get('nlp', 0); last_save = time.time()
def score(g):
    global nlp
    B = build(g)
    if B is None: return None
    U = len(B[1])
    if U <= K2: return (0, float(U), U), B, None
    nu = pack_of(B); nlp += 1
    return (1, float(U - 2 * nu), U), B, nu
def new_start():
    global restarts
    restarts += 1
    if START == 'samples' and samples: return samples[(restarts - 1) % len(samples)]
    return rng.integers(-R, R + 1, size=(N, 3)).tolist()
while elapsed() < budget and not stop['now']:
    if cur is None or stale >= STALE:
        cur = new_start(); e = score(cur)
        if e is None: cur = None; continue
        cur_sc = e[0]; stale = 0
    g2 = [list(r) for r in cur]; i = int(rng.integers(N)); sg = [0.3, 0.1, 0.03, 0.01][int(rng.integers(4))]
    g2[i] = [int(x + rng.normal() * sg * R) for x in g2[i]]; st['steps'] += 1
    e = score(g2)
    if e is None: stale += 1; continue
    sc, B, res = e; _, v, U = sc
    if res is not None and v > K2:
        st['viol'] += 1; val, lres = lpval(B); cert = exact_cert(B, lres) if lres is not None else None
        log('*** packing bound %d > k^2 %d (U %d, nu %d); LP value %.6f, certified LP bound %s' % (v, K2, U, res, val, cert))
        emit('PACK_FAIL', U=U, nu=res, packbound=v, lp=val, cert=str(cert), g=g2)
    if res is not None and v == K2 and U > K2 and str(U) not in eqU:
        eqU[str(U)] = 1; emit('pack_equality_U_gt_k2', U=U, nu=res, g=g2); log('packing bound = k^2 with U = %d (> k^2)' % U)
    stale = 0 if sc > tuple(cur_sc) else stale + 1
    if sc >= tuple(cur_sc): cur, cur_sc = g2, sc
    if st['best'] is None or sc > tuple(st['best']):
        st['best'] = list(sc); emit('record', U=U, lp=v, g=g2); log('record: U>k^2 %d, packing bound %.0f (k^2 %d), U %d, step %d, restart %d, LPs solved %d' % (sc[0], v, K2, U, st['steps'], restarts, nlp))
    if time.time() - last_save > 30:
        st['elapsed'] = elapsed(); st['rng'] = rng_state(rng); st['extra'] = dict(restarts=restarts, cur=cur, cur_sc=list(cur_sc), stale=stale, eqU=eqU, nlp=nlp); save_state(st); last_save = time.time()
st['elapsed'] = elapsed(); st['rng'] = rng_state(rng); st['extra'] = dict(restarts=restarts, cur=cur, cur_sc=list(cur_sc) if cur_sc else None, stale=stale, eqU=eqU, nlp=nlp); save_state(st)
log('END%s: steps %d, restarts %d, LPs solved %d, best (LP, U) %s, violations %d, LP = k^2 with U > k^2 at U = %s'
    % (' (stopped)' if stop['now'] else '', st['steps'], restarts, nlp, st['best'], st['viol'], sorted(map(int, eqU))))
