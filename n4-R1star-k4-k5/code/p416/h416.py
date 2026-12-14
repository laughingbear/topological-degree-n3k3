"""P416 (prereg 2026-12-12 15:27 PT): preregistered kill test of (E_H).  Own code; cells from p413/edgecore.structure.
Phi_H = max over eta on the crossing pairs of sum iota*eta, subject to <= 2 sign changes (cyclic) on every cell holding >= 4 crossing pairs.
Resumable: append-only JSONL results (flushed per line) and an atomic state file per worker; rerun with the same TAG to resume.
usage (cwd work/):  python p416/h416.py sweep TAG K SEED HOURS
                    python p416/h416.py climb TAG K SEED HOURS START      (START = rand | samples)"""
import sys, os, json, time, math, random, itertools, signal
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p413'))
from edgecore import structure
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
MODE, TAG, K, SEED, HOURS = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
START = sys.argv[6] if len(sys.argv) > 6 else None
N = 2 * K + 2; K2 = K * K; R = 10 ** 6
OUT = 'p416/out'; STATE = '%s/state_%s.json' % (OUT, TAG)
LOGF = open('%s/h416_%s.log' % (OUT, TAG), 'a')
def log(*a):
    s = time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush(); os.fsync(LOGF.fileno())
RES = open('%s/h416_%s_results.jsonl' % (OUT, TAG), 'a')
def emit(kind, **d):
    d['kind'] = kind; d['t'] = time.strftime('%H:%M:%S'); RES.write(json.dumps(d) + '\n'); RES.flush(); os.fsync(RES.fileno())
log('# command: python p416/h416.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)   pid %d' % os.getpid())

def cells_of(G):
    pos, H, cycles = structure(G); cl = set()
    for cyc in cycles:
        sub = [S for S in cyc if S in H]
        if len(sub) >= 4:
            rots = [tuple(sub[t:] + sub[:t]) for t in range(len(sub))]; rr = [tuple(reversed(x)) for x in rots]
            cl.add(min(rots + rr))
    return H, sorted(cl)
def sig_of(H, cl): return json.dumps([sorted([list(S), io] for S, io in H.items()), [[list(S) for S in c] for c in cl]])
def phiH_enum(H, cl):            # routine 1: vectorised exhaustive enumeration
    Hs = sorted(H); U = len(Hs); ix = {S: n for n, S in enumerate(Hs)}
    if U == 0: return 0, None
    io = np.array([H[S] for S in Hs], np.int64)
    bits = ((np.arange(1 << U)[:, None] >> np.arange(U)[None, :]) & 1).astype(np.int8) * 2 - 1
    ok = np.ones(1 << U, bool)
    for c in cl:
        cols = bits[:, [ix[S] for S in c]]
        ok &= (cols != np.roll(cols, -1, axis=1)).sum(1) <= 2
    vals = bits @ io; vals[~ok] = -10 ** 9; b = int(vals.argmax())
    return int(vals[b]), {S: int(bits[b, ix[S]]) for S in Hs}
def phiH_check(H, cl, target):   # routine 2 (independent): backtracking; is there a valid eta with value >= target?
    Hs = sorted(H, key=lambda S: (S[3], S[1])); io = [H[S] for S in Hs]; U = len(Hs); pos = {S: n for n, S in enumerate(Hs)}
    cells = [[pos[S] for S in c] for c in cl]; last = [max(c) for c in cells]; byl = {}
    for n, c in enumerate(cells): byl.setdefault(last[n], []).append(c)
    suffix = [0] * (U + 1)
    for n in range(U - 1, -1, -1): suffix[n] = suffix[n + 1] + abs(io[n])
    e = [0] * U
    def rec(n, val):
        if val + suffix[n] < target: return False
        if n == U: return True
        for s in (1, -1):
            e[n] = s; good = True
            for c in byl.get(n, []):
                if sum(e[c[t]] != e[c[(t + 1) % len(c)]] for t in range(len(c))) > 2: good = False; break
            if good and rec(n + 1, val + io[n] * s): return True
        e[n] = 0; return False
    return rec(0, 0)
def phiH_milp(H, cl):
    Hs = sorted(H); ix = {S: n for n, S in enumerate(Hs)}; nH = len(Hs)
    if nH == 0: return 0
    nC = sum(len(c) for c in cl); nv = nH + nC
    A = lil_matrix((max(1, 2 * nC + len(cl)), nv)); lo = []; hi = []; r = 0; off = nH
    for c in cl:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1
            A[r, off + t] = 1; A[r, a] = 1; A[r, b] = -1; lo.append(0); hi.append(np.inf); r += 1
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(2); r += 1; off += m
    cvec = np.zeros(nv)
    for S, io in H.items(): cvec[ix[S]] = -2 * io
    cons = [LinearConstraint(A.tocsr()[:r], np.array(lo), np.array(hi))] if cl else []
    res = milp(cvec, constraints=cons, integrality=np.ones(nv), bounds=Bounds(0, 1), options=dict(time_limit=120, mip_rel_gap=0))
    return int(round(-res.fun - sum(H.values())))
def phiH(H, cl): return phiH_enum(H, cl)[0] if len(H) <= 18 else phiH_milp(H, cl)
def generic_G(arr): return [tuple(int(x) for x in row) for row in arr]
def evaluate(G):
    try: H, cl = cells_of(G)
    except AssertionError: return None
    return len(H), phiH(H, cl), H, cl

# ---- state (atomic) ----
def save_state(st):
    tmp = STATE + '.tmp'
    with open(tmp, 'w') as f: json.dump(st, f); f.flush(); os.fsync(f.fileno())
    os.replace(tmp, STATE)
def rng_state(rng): return rng.bit_generator.state
st = json.load(open(STATE)) if os.path.exists(STATE) else None
rng = np.random.default_rng(SEED)
if st:
    rng.bit_generator.state = st['rng']; log('RESUMED from state: steps %d, elapsed %.0f s' % (st['steps'], st['elapsed']))
else:
    st = dict(steps=0, elapsed=0.0, best=None, viol=0, extra={}); log('fresh start')
budget = HOURS * 3600; t_start = time.time(); el0 = st['elapsed']; last_save = time.time()
def elapsed(): return el0 + time.time() - t_start
stop = {'now': False}
def onterm(*a): stop['now'] = True
signal.signal(signal.SIGTERM, onterm)
def violation(G, U, v, H, cl):
    ok2 = phiH_check(H, cl, K2 + 1)
    emit('VIOLATION_CANDIDATE', U=U, phi_H=v, k2=K2, second_routine_confirms=bool(ok2), g=[list(r) for r in G])
    log('*** Phi_H %d > k^2 %d (U %d); second routine confirms: %s' % (v, K2, U, ok2)); st['viol'] += 1

if MODE == 'sweep':
    seen = st['extra'].get('nsig', 0); cache = {}
    sigfile = '%s/h416_%s_signatures.jsonl' % (OUT, TAG)
    if os.path.exists(sigfile):
        for line in open(sigfile):
            d = json.loads(line); cache[d['sig']] = d['phi_H']
    log('signatures loaded: %d' % len(cache)); SF = open(sigfile, 'a')
    hist = st['extra'].get('hist', {})
    while elapsed() < budget and not stop['now']:
        G = generic_G(rng.integers(-R, R + 1, size=(N, 3))); st['steps'] += 1
        try: H, cl = cells_of(G)
        except AssertionError: continue
        s = sig_of(H, cl)
        if s not in cache:
            v = phiH(H, cl); cache[s] = v
            SF.write(json.dumps(dict(sig=s, U=len(H), phi_H=v, ncells=len(cl), g=[list(r) for r in G])) + '\n'); SF.flush(); os.fsync(SF.fileno())
            if v > K2: violation(G, len(H), v, H, cl)
            if st['best'] is None or (v, len(H)) > tuple(st['best']):
                st['best'] = [v, len(H)]; emit('record', U=len(H), phi_H=v, g=[list(r) for r in G]); log('record: Phi_H %d (k^2 %d), U %d, step %d, signatures %d' % (v, K2, len(H), st['steps'], len(cache)))
        key = '%d|%d' % (len(H), cache[s]); hist[key] = hist.get(key, 0) + 1
        if time.time() - last_save > 30:
            st['elapsed'] = elapsed(); st['extra'] = dict(nsig=len(cache), hist=hist); st['rng'] = rng_state(rng); save_state(st); last_save = time.time()
    st['elapsed'] = elapsed(); st['extra'] = dict(nsig=len(cache), hist=hist); st['rng'] = rng_state(rng); save_state(st)
    log('END%s: steps %d, distinct signatures %d, best (Phi_H, U) %s, violations %d, max U seen %d'
        % (' (stopped)' if stop['now'] else '', st['steps'], len(cache), st['best'], st['viol'], max(int(k.split('|')[0]) for k in hist) if hist else -1))
elif MODE == 'climb':
    samples = []
    if START == 'samples':
        for src, ks in (('p408', (K,)), ('p407', (K,))):
            for k in ks:
                fn = '%s/out/samples%s_k%d.json' % (src, src[1:], k)
                if os.path.exists(fn):
                    for s in json.load(open(fn)): samples.append([[int(round(float.fromhex(z) * R)) for z in row] for row in s['g']])
        log('start paths: %d sample paths' % len(samples))
    ex = st['extra']; restarts = ex.get('restarts', 0); cur = ex.get('cur'); cur_sc = tuple(ex['cur_sc']) if ex.get('cur_sc') else None
    stale = ex.get('stale', 0); eqU = ex.get('eqU', {})
    def new_start():
        global restarts
        restarts += 1
        if START == 'samples' and samples: return samples[(restarts - 1) % len(samples)]
        return rng.integers(-R, R + 1, size=(N, 3)).tolist()
    while elapsed() < budget and not stop['now']:
        if cur is None or stale >= 600:
            cur = new_start(); e = evaluate(generic_G(cur))
            if e is None: cur = None; continue
            cur_sc = (e[1], e[0]); stale = 0
        g2 = [list(r) for r in cur]; i = int(rng.integers(N)); sg = [0.3, 0.1, 0.03, 0.01][int(rng.integers(4))]
        g2[i] = [int(x + rng.normal() * sg * R) for x in g2[i]]; st['steps'] += 1
        e = evaluate(generic_G(g2))
        if e is None: stale += 1; continue
        U, v, H, cl = e; sc = (v, U)
        if v > K2: violation(generic_G(g2), U, v, H, cl)
        if v == K2 and U > K2 and str(U) not in eqU:
            eqU[str(U)] = 1; emit('equality_U_gt_k2', U=U, phi_H=v, g=g2); log('Phi_H = k^2 with U = %d (> k^2)' % U)
        stale = 0 if sc > cur_sc else stale + 1
        if sc >= cur_sc: cur, cur_sc = g2, sc
        if st['best'] is None or sc > tuple(st['best']):
            st['best'] = list(sc); emit('record', U=U, phi_H=v, g=g2); log('record: Phi_H %d (k^2 %d), U %d, step %d, restart %d' % (v, K2, U, st['steps'], restarts))
        if time.time() - last_save > 30:
            st['elapsed'] = elapsed(); st['rng'] = rng_state(rng); st['extra'] = dict(restarts=restarts, cur=cur, cur_sc=list(cur_sc), stale=stale, eqU=eqU); save_state(st); last_save = time.time()
    st['elapsed'] = elapsed(); st['rng'] = rng_state(rng); st['extra'] = dict(restarts=restarts, cur=cur, cur_sc=list(cur_sc) if cur_sc else None, stale=stale, eqU=eqU); save_state(st)
    log('END%s: steps %d, restarts %d, best (Phi_H, U) %s, violations %d, Phi_H = k^2 with U > k^2 at U = %s'
        % (' (stopped)' if stop['now'] else '', st['steps'], restarts, st['best'], st['viol'], sorted(map(int, eqU))))
