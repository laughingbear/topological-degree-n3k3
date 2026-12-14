"""P398: inductive test of the end lemma. For stored real paths P' search over prepended pairs (g0, g1) to maximise the
row-1 chain game R1(g0, g1; P') (Lemma 2, peel395.py) and compare with -game(P'). Statement (S): max R1 <= -game(P').
usage: python pre398.py validate NVAL SEED OUT.json
       python pre398.py search GROUPS PART NPARTS E_CENSUS E_OTHER E_ZERO SEED OUT.json   (GROUPS comma list: census,bound,ref,p393)"""
import sys, os, json, time, math, random, itertools, glob, collections
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..')
sys.path.insert(0, os.path.join(ROOT, 'p394'))
import common394 as C
W = C.W; I = C.I; WK = C.WK; Gr = C.F.Gr; L = W.L
DATA = os.path.join(ROOT, 'data')
COORD_SETS = {'stored', 'tight', 'walks', 'bwwalks'}

def unit(x): return x / np.linalg.norm(x)

# ---------------------------------------------------------------- states
def census_items():
    rows = json.load(open(os.path.join(DATA, 'census385_states.json')))['kept']
    cache = {}; out = []; stats = collections.Counter()
    def src_g(src, idx):
        if src not in cache:
            d = json.load(open(os.path.join(DATA, 'census_src', src)))
            if isinstance(d, dict): d = d.get('states', d.get('reservoir'))
            cache[src] = d
        return cache[src][idx].get('g')
    for i, r in enumerate(rows):
        real = r['set'] in COORD_SETS or (r['set'] == 'wave1' and 'realA' in r['src'])
        if not real: stats['abstract'] += 1; continue
        g = src_g(r['src'], r['idx'])
        if g is None or len(g) != r['N']: stats['no_g'] += 1; continue
        v = WK.exact_signs(g, C.tix(r['N']))
        if v is None or not (v == np.array(r['chi'], dtype=np.int8)).all(): stats['chi_mismatch'] += 1; continue
        stats['kept'] += 1
        out.append(dict(group='census', name='census#%d' % i, N=r['N'], vec=v, g=g, game_stored=int(r['game'])))
    return out, stats

def p393_items():
    gl = []
    for f in sorted(glob.glob(os.path.join(ROOT, 'p393', 'out', 'w393_N22_s41*.json'))):
        d = json.load(open(f))
        for key in ('best', 'top'):
            for j, x in enumerate(d.get(key, [])):
                gl.append(('%s:%s%d' % (os.path.basename(f), key, j), x['g']))
    return C.coord_items('p393', gl)

def load(groups):
    import pickle
    cf = os.path.join(HERE, 'cache', 'items_%s.pkl' % '_'.join(sorted(groups)))
    if os.path.exists(cf): return pickle.load(open(cf, 'rb'))
    res = _load(groups); os.makedirs(os.path.dirname(cf), exist_ok=True); pickle.dump(res, open(cf, 'wb')); return res

def _load(groups):
    items = []; stats = {}
    if 'census' in groups:
        c, st = census_items(); items += c; stats['census'] = dict(st)
    rest = [g for g in groups if g in ('bound', 'ref')]
    if rest: items += C.load(rest)
    if 'p393' in groups: items += p393_items()
    seen = set(); out = []
    if 'peel' in groups:   # calibration: P' = P minus its first two vectors; the true prefix gives a known R1
        pe = []
        for x in items:
            if (x['N'] - 2) // 2 < 5: continue
            v = x['vec']; N = x['N']
            pe.append(dict(group=x['group'] + '-peel', name=x['name'] + ':peel', N=N - 2, g=x['g'][2:],
                           vec=WK.exact_signs(x['g'][2:], C.tix(N - 2)), known_R1=R1_fast(v, N), known_g0=x['g'][0], known_g1=x['g'][1]))
        items = items + pe
    for x in items:
        b = (x['N'], x['vec'].tobytes() if x['vec'] is not None else None)
        if x['vec'] is None or b in seen: stats['dup'] = stats.get('dup', 0) + 1; continue
        seen.add(b); out.append(x)
    return out, stats

def game_of_vec(vec, N):
    chi = W.FastChi(N, vec, C.tix(N)); G = I.build(chi); G['chi'] = chi; A = I.abstract(G)
    return int(I.game_dp(A, G['k'], W.BT, W.WT))

# ---------------------------------------------------------------- R1
def R1_full(vec, N):
    """peel395.peel code path (row-1 part), on the full structure of P"""
    chi = W.FastChi(N, vec, C.tix(N)); G = I.build(chi); G['chi'] = chi; A = I.abstract(G); k = G['k']
    go = Gr.Game(A, k)
    row = [f for f in A if (A[f]['kind'] == 'W' and A[f]['s'] == 1) or (A[f]['kind'] == 'B' and A[f]['st'][0] == 1)]
    Y = [frozenset({0, 1, 2, 2 * t + 1}) for t in range(2, k)]; Y = [q for q in Y if q in go.taus]
    X = [frozenset({2, 2 * t - 1, 2 * t, 2 * t + 1}) for t in range(3, k + 1)]; X = [q for q in X if q in go.taus]
    best = None
    for bits in itertools.product((0, 1), repeat=len(Y)):
        Lo = {q: 0 for q in X}; Lo[('mu', 2)] = 1; Lo.update(zip(Y, bits))
        v = sum(go.fcost(f, Lo) for f in row)
        best = v if best is None else min(best, v)
    return int(best)

def row_faces(chi, k):
    """abstract data (as I.abstract) of W(1), B(1,3..k); a port facet counts as shared iff it lies on two row-1 cycles
    (a facet containing labels 0 and 1 lies only on row-1 faces)"""
    faces = [(1, 4)] + [(1, 2 * t) for t in range(3, k + 1)]
    fd = {}; cyc = {}
    for f in faces:
        T = L.T_of(*f); kind = 'W' if f == (1, 4) else 'B'
        d = L.face_data6(chi.restrict(T), kind); fd[f] = d
        cyc[f] = [frozenset(T[x] for x in range(6) if x not in e) for e in d['cycle']]
    own = collections.Counter(Q for f in faces for Q in cyc[f])
    A = {}
    for f in faces:
        T = L.T_of(*f); d = fd[f]; kind, nm = L.face_name(f)
        Pd = L.BLOCK_PORT if kind == 'B' else L.WIN_PORT
        ports = {}
        for e in d['ports']:
            Q = frozenset(T[x] for x in range(6) if x not in e)
            ports[Pd[e][0]] = Q if (own[Q] == 2 and 0 in Q and 1 in Q) else None
        if kind == 'B':
            A[f] = dict(kind='B', st=nm, c=len(d['H']), ports=ports)
        else:
            names = {v[0] for v in d['H'].values()}
            A[f] = dict(kind='W', s=nm, tile=frozenset(x for x in names if x[0] in 'ab'),
                        sing=frozenset(x for x in names if x[0] == 'S'), ports=ports)
    return faces, A

def R1_fast(vec, N, want_faces=False):
    k = (N - 2) // 2; chi = W.FastChi(N, vec, C.tix(N)); faces, A = row_faces(chi, k)
    # chain DP over the Y(1,t) labels, t = 2..k-1; face W(1) touches Y(1,2); B(1,t) touches Y(1,t-1), Y(1,t)
    Yt = {t: frozenset({0, 1, 2, 2 * t + 1}) for t in range(2, k)}
    def cost(f, lab): return I.face_cost(A[f], lab, W.BT, W.WT, k)
    base = {('mu', 2): 1}
    # state: value of Y(1,t) (0/1); dp[y] = min cost of faces W(1), B(1,3..t) given Y(1,t) = y
    dp = {}; arg = {}
    for y in (0, 1):
        lab = dict(base); lab[Yt[2]] = y; dp[y] = cost((1, 4), lab); arg[y] = [y]
    for t in range(3, k + 1):
        nd = {}; na = {}
        for y2 in ((0, 1) if t < k else (0,)):
            best = None
            for y1 in (0, 1):
                lab = dict(base); lab[Yt[t - 1]] = y1
                if t < k: lab[Yt[t]] = y2
                v = dp[y1] + cost((1, 2 * t), lab)
                if best is None or v < best: best, ba = v, arg[y1] + ([y2] if t < k else [])
            nd[y2] = best; na[y2] = ba
        dp, arg = nd, na
    r = int(dp[0])
    if not want_faces: return r
    lab = dict(base); lab.update({Yt[t]: arg[0][t - 2] for t in range(2, k)})
    return r, {L.face_name(f)[0] + str(L.face_name(f)[1]): int(cost(f, lab)) for f in faces}

# ---------------------------------------------------------------- search
class Prefixer:
    def __init__(self, g, N):
        self.G = np.array([unit(np.array(p, dtype=float)) for p in g]); self.N = N + 2; self.tix = C.tix(N + 2)
    def vec(self, g0, g1):
        return W.chi_vec_from_coords(np.vstack([g0, g1, self.G]), self.tix)
    def coords(self, g0, g1): return np.vstack([g0, g1, self.G])

def search(x, E, rng, nrng):
    pf = Prefixer(x['g'], x['N']); Gp = pf.G; M = len(Gp); evals = 0
    def ev(g0, g1):
        nonlocal evals
        v = pf.vec(g0, g1)
        if v is None: return None
        evals += 1; return R1_fast(v, pf.N)
    def rstart():
        r = rng.random()
        if r < 0.3: return unit(nrng.normal(size=3)), unit(nrng.normal(size=3))
        if r < 0.7:
            s = rng.choice((0.05, 0.3)); g1 = unit(Gp[0] + s * nrng.normal(size=3)); return unit(g1 + s * nrng.normal(size=3)), g1
        a, b = rng.randrange(M), rng.randrange(M); s = rng.choice((0.05, 0.3))
        return unit(rng.choice((1, -1)) * Gp[a] + s * nrng.normal(size=3)), unit(rng.choice((1, -1)) * Gp[b] + s * nrng.normal(size=3))
    best = (None, None, None); starts = []
    nst = max(8, E // 4)
    while evals < nst:
        g0, g1 = rstart(); r = ev(g0, g1)
        if r is None: continue
        starts.append((r, g0, g1))
        if best[0] is None or r > best[0]: best = (r, g0, g1)
    starts.sort(key=lambda z: -z[0]); nch = 4; per = max(1, (E - evals) // nch); T0 = 0.3
    for c in range(nch):
        r, g0, g1 = starts[c % len(starts)]; stop = evals + per
        while evals < stop:
            m = rng.random(); a0, a1 = g0.copy(), g1.copy()
            if m < 0.85:
                which = rng.random() < 0.5; sc = rng.choice((0.02, 0.1, 0.4))
                if which: a0 = unit(a0 + sc * nrng.normal(size=3))
                else: a1 = unit(a1 + sc * nrng.normal(size=3))
            elif m < 0.95:
                if rng.random() < 0.5: a0 = -a0
                else: a1 = -a1
            else: a0, a1 = a1, a0
            r2 = ev(a0, a1)
            if r2 is None: continue
            if r2 >= r or rng.random() < math.exp((r2 - r) / T0):
                r, g0, g1 = r2, a0, a1
                if r > best[0]: best = (r, g0, g1)
    return best, evals

def finish(x, best, evals, t0):
    r, g0, g1 = best; pf = Prefixer(x['g'], x['N']); N = pf.N
    ex = WK.exact_signs(pf.coords(g0, g1).tolist(), pf.tix)
    rex = R1_fast(ex, N) if ex is not None else None
    _, fc = R1_fast(ex if ex is not None else pf.vec(g0, g1), N, want_faces=True)
    gP = game_of_vec(ex, N) if ex is not None else None
    return dict(group=x['group'], name=x['name'], Np=x['N'], kp=(x['N'] - 2) // 2, gameP1=x['gameP1'], maxR1=int(r),
                known_R1=x.get('known_R1'), slack=-x['gameP1'] - max(int(r), x.get('known_R1', -10**9)), R1_exact=rex, gameP=gP, facecosts=fc, evals=evals, secs=round(time.time() - t0, 2),
                g0=[float(z) for z in g0], g1=[float(z) for z in g1])

def main(argv):
    mode = argv[0]
    if mode == 'validate':
        nval, seed, outj = int(argv[1]), int(argv[2]), argv[3]
        rng = random.Random(seed); nrng = np.random.default_rng(seed)
        items, st = load(['census', 'bound', 'ref', 'p393'])
        by = collections.defaultdict(list)
        for x in items: by[(x['group'], x['N'])].append(x)
        keys = sorted(by); mism = []; n = 0; tf = tq = 0.0
        while n < nval:
            key = keys[n % len(keys)]; x = by[key][rng.randrange(len(by[key]))]; pf = Prefixer(x['g'], x['N'])
            s = rng.choice((0.05, 0.3, 2.0)); g1 = unit(pf.G[0] + s * nrng.normal(size=3)); g0 = unit(g1 + s * nrng.normal(size=3))
            v = pf.vec(g0, g1)
            if v is None: continue
            a = time.time(); rf = R1_full(v, pf.N); tf += time.time() - a
            a = time.time(); rq = R1_fast(v, pf.N); tq += time.time() - a
            n += 1
            if rf != rq: mism.append(dict(name=x['name'], N=pf.N, full=rf, fast=rq))
        res = dict(argv=argv, n=n, mismatches=len(mism), first=mism[:10], t_full=tf / n, t_fast=tq / n, groups={'%s:%d' % k: len(v) for k, v in by.items()}, load_stats=st)
        json.dump(res, open(outj, 'w'), indent=1); print(json.dumps({k: v for k, v in res.items() if k != 'first'})); return
    groups = argv[1].split(','); part, nparts = int(argv[2]), int(argv[3]); Ec, Eo, Ez = int(argv[4]), int(argv[5]), int(argv[6])
    seed, outj = int(argv[7]), argv[8]; maxn = int(argv[9]) if len(argv) > 9 else None
    rng = random.Random(seed * 1000 + part); nrng = np.random.default_rng(seed * 1000 + part)
    items, st = load(groups); items = items[part::nparts]
    if maxn: items = items[:maxn]
    rows = []; T0 = time.time()
    for x in items:
        t0 = time.time(); x['gameP1'] = game_of_vec(x['vec'], x['N'])
        if 'game_stored' in x: assert x['gameP1'] == x['game_stored'], x['name']
        E = Ec if x['group'] in ('census', 'census-peel') else (Ez if (x['gameP1'] == 0 and x['N'] >= 18) else Eo)
        best, evals = search(x, E, rng, nrng); rows.append(finish(x, best, evals, t0))
        if len(rows) % 50 == 0:
            json.dump(dict(argv=argv, partial=True, rows=rows), open(outj, 'w'))
    json.dump(dict(argv=argv, load_stats=st, elapsed=time.time() - T0, rows=rows), open(outj, 'w'))
    print('part %d: %d states, %.0f s, failures %d' % (part, len(rows), time.time() - T0, sum(r['slack'] < 0 for r in rows)))
if __name__ == '__main__':
    main(sys.argv[1:])
