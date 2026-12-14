"""Items 2 and 8 (OWN): Lemma 2 (peeling) and Lemma 2+.
For each state P (k >= 4): P' = P minus g_0, g_1 (from coordinates when present, else the sign array restricted to 2..N-1).
 - structural check of the proof: faces of P' <-> faces of P outside row 1 / W(1): same H names, same port names on the cycle,
   same sharing status of every port except X(1,t) (shared in P possibly, partnerless in P'); S(2) <-> fixed S'(1);
   the only facets of row-1 faces avoiding labels 0,1 are X(1,t) and S(2).
 - identity on random labellings: cost_P(L' shifted + Y + X(1,.)=0 + mu_2=1) == cost_P'(L') + Row1(Y)
 - R1 from its definition (own DP over Y(1,t), X(1,t) := 0, mu_2 := 1), game(P), game(P'), gap = game(P') + R1 - game(P)
 - parity bookkeeping: #odd structures (B2 with 4 priced ports, exception windows with both ports priced) on optimal labellings
 - Lemma 2+: exact form min over (x, m) of R1(x, m) + Gamma(P'; x, m); authors' form (m = 1 fixed); literal form (x also on
   ports of P' whose X(1,t) is not on B(1,t)'s cycle).
 - the mirror (last end) via reversal, eps = +1.
usage: python3 item2_peel.py PKG OUT.json LOG [census_every]"""
import sys, os, json, time, itertools, collections, glob, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import ownlib as O

PKG, OUTJ, LOGF = sys.argv[1], sys.argv[2], sys.argv[3]; CEV = int(sys.argv[4]) if len(sys.argv) > 4 else 10
LOG = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 item2_peel.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
rng = random.Random(2014)

def row1_faces(k): return [('W', 1)] + [('B', (1, t)) for t in range(3, k + 1)]
def shift_face(f):     # face of P' -> face of P
    if f[0] == 'W': return ('W', f[1] + 1)
    return ('B', (f[1][0] + 1, f[1][1] + 1))
def shift_set(Q, d): return frozenset(x + d for x in Q)

def structural(S, Sp):
    """returns list of problems found (empty = proof's structural claims hold on this state)"""
    k = S.k; bad = []
    row1 = set(row1_faces(k))
    for fp in Sp.faces:
        f = shift_face(fp)
        if f in row1 or f not in S.cyc: bad.append(('map', fp)); continue
        if S.H[f] != Sp.H[fp]: bad.append(('H', fp))
        if set(S.ports[f]) != set(Sp.ports[fp]): bad.append(('ports', fp))
        for nm, Q in S.ports[f].items():
            Qp = Sp.ports[fp][nm]
            if shift_set(Qp, 2) != Q: bad.append(('portset', fp, nm))
            isX1 = (f[0] == 'B' and nm == 'Xup' and f[1][0] == 2) or (f == ('W', 2) and nm == 'Xup')
            if isX1:
                if Qp in Sp.shared: bad.append(('X1 shared in P\'', fp))
            elif (Q in S.shared) != (Qp in Sp.shared): bad.append(('share', fp, nm))
    if len(Sp.faces) != len(S.faces) - len(row1): bad.append(('count',))
    for f in row1:
        for Q in S.cyc[f]:
            if 0 not in Q and 1 not in Q:
                ok = Q == O.Sset(3, 5) or any(Q == O.Xset(1, t) for t in range(3, k + 1))
                if not ok: bad.append(('row1 facet avoiding 0,1', f, sorted(Q)))
    return bad

def lab_cost(S, fixed, faces=None):
    faces = faces if faces is not None else S.faces
    return sum(int(S.factor(f, bt, wt, fixed)[1]) for f in faces)

def identity_check(S, Sp, ntries=2):
    k = S.k; mism = 0
    X1 = [('P', O.Xset(1, t)) for t in range(3, k + 1) if ('P', O.Xset(1, t)) in S.vix]
    Y1 = [('P', O.Yset(1, t)) for t in range(2, k) if ('P', O.Yset(1, t)) in S.vix]
    for _ in range(ntries):
        Lp = {v: rng.randint(0, 1) for v in Sp.vars}
        L = {}
        for v, b in Lp.items():
            L[('P', shift_set(v[1], 2)) if v[0] == 'P' else ('mu', v[1] + 1)] = b
        for v in X1: L[v] = 0
        L[('mu', 2)] = 1
        for v in Y1: L[v] = rng.randint(0, 1)
        extra = set(S.vars) - set(L)
        if extra: return None, ('labels of P not covered', extra)
        lhs = lab_cost(S, L); rhs = lab_cost(Sp, Lp) + lab_cost(S, L, row1_faces(k))
        mism += lhs != rhs
    return mism, None

def R1_of(S, x=None, m=1):
    """row-1 chain game: min over Y(1,t) labels; X(1,t) fixed to x_t (default 0), mu_2 fixed to m"""
    k = S.k; fixed = {('mu', 2): m}
    for t in range(3, k + 1):
        v = ('P', O.Xset(1, t))
        if v in S.vix: fixed[v] = (x or {}).get(t, 0)
    return O.game(S, bt, wt, fixed, faces=row1_faces(k))

def nodd_opt(S, fixed=None):
    """exact min of cost over labellings with an even / odd number of 'odd' faces, where a face is odd under an assignment iff
    its table cost differs in parity from base + |priced| (+ [Sl not on cycle] sl + [Su not on cycle] su for windows).
    By the table parity law (checked exhaustively in item2_parity_law) cost(L) = pi(P) + #odd(L) mod 2 for every labelling."""
    fixed = fixed or {}
    fs = sorted(S.faces, key=lambda f: (f[1], 0) if f[0] == 'W' else (f[1][0], f[1][1]))
    facs = []; prev = None
    for i, f in enumerate(fs):
        vl, arr, odd = S.factor(f, bt, wt, fixed, want_odd=True)
        cur = ('par', i)
        big = np.full((2,) * (len(vl) + 2), 10 ** 6, dtype=np.int64)
        for bits in itertools.product((0, 1), repeat=len(vl)):
            for pp in (0, 1):
                big[bits + (pp, pp ^ int(odd[bits]))] = arr[bits]
        if prev is None: facs.append((vl + [cur], big[..., 0, :]))
        else: facs.append((vl + [prev, cur], big))
        prev = cur
    out = {}
    for par in (0, 1):
        sel = np.full((2,), 10 ** 6, dtype=np.int64); sel[par] = 0
        v = O.minplus_eliminate(facs + [([prev], sel)], None)
        out[par] = v if v < 10 ** 5 else None
    return out

def lemma2plus(S, Sp):
    """exact boundary decomposition and the two weaker readings"""
    k = S.k
    xs = [t for t in range(3, k + 1) if ('P', O.Xset(1, t)) in S.vix]           # X(1,t) shared in P
    # ports of P' that are Xup of B'(1,t-1) / W'(1) on the cycle (all partnerless in P')
    ppx = []
    for t in range(3, k + 1):
        fp = ('W', 1) if t == 3 else ('B', (1, t - 1))
        if 'Xup' in Sp.ports[fp]: ppx.append(t)
    def Gamma(xd, m):
        force = set()
        for t, b in xd.items():
            if b:
                fp = ('W', 1) if t == 3 else ('B', (1, t - 1)); force.add((fp, 'Xup'))
        return O.game(Sp, bt, wt, None, force=force, slfix={1: m})
    exact = None; auth = None; lit = None
    for m in (0, 1):
        for bits in itertools.product((0, 1), repeat=len(xs)):
            xd = dict(zip(xs, bits)); v = R1_of(S, xd, m) + Gamma(xd, m)
            exact = v if exact is None else min(exact, v)
            if m == 1: auth = v if auth is None else min(auth, v)
    for bits in itertools.product((0, 1), repeat=len(ppx)):
        xd = dict(zip(ppx, bits)); xr = {t: b for t, b in xd.items() if t in xs}
        v = R1_of(S, xr, 1) + Gamma(xd, 1)
        lit = v if lit is None else min(lit, v)
    return dict(exact=exact, auth=auth, literal=lit, nx=len(xs), nppx=len(ppx), extra_ppx=len(set(ppx) - set(xs)))

def analyse(C, coords, name, group, want_plus):
    S = O.State(C); k = S.k
    if coords is not None: Cp = O.chi_from_coords(coords[2:])
    else: Cp = np.ascontiguousarray(C[2:, 2:, 2:])
    Sp = O.State(Cp)
    if coords is not None:
        assert (Cp == C[2:, 2:, 2:]).all()
    st = structural(S, Sp); mism, err = identity_check(S, Sp)
    g = O.game(S, bt, wt); gp = O.game(Sp, bt, wt); R1 = R1_of(S)
    r = dict(group=group, name=name, k=k, game=g, gP1=gp, R1=R1, gap1=gp + R1 - g, struct=len(st), mism=mism, err=str(err) if err else None)
    # parity bookkeeping
    par = nodd_opt(S)
    r['game_even_odd'] = (par[0], par[1]); r['U0'] = O.U0(S, bt, wt)
    # last end via reversal
    Cr = O.reverse_chi(C, 1); Sr = O.State(Cr); Srp = O.State(np.ascontiguousarray(Cr[2:, 2:, 2:]))
    r['gPk'] = O.game(Srp, bt, wt); r['Rk'] = R1_of(Sr); r['gapk'] = r['gPk'] + r['Rk'] - g
    r['struct'] += len(structural(Sr, Srp))
    if want_plus:
        r['plus'] = lemma2plus(S, Sp)
    if st: r['struct_detail'] = str(st[:3])
    return r

def load_all():
    items = []
    cen = json.load(open(os.path.join(PKG, 'data/census385_states.json')))['kept']
    real = set(json.load(open(os.path.join(PKG, 'data/census_real_idx.json')))['idx'])
    for i, r in enumerate(cen):
        if (int(r['N']) - 2) // 2 < 4: continue
        if i % CEV and i not in (3240, 3454, 259): continue
        v = json.loads(r['chi']) if isinstance(r['chi'], str) else r['chi']
        items.append(('census' + ('-real' if i in real else '-abs'), 'census#%d' % i, O.chi_from_vec(v, int(r['N'])), None))
    kl = json.load(open(os.path.join(PKG, 'data/p384/w384_abs_N14_s41.json'))); seen = set()
    for j, x in enumerate(kl['kills']):
        if tuple(x['vec']) in seen: continue
        seen.add(tuple(x['vec'])); items.append(('kill', 'kill%d' % j, O.chi_from_vec(x['vec'], kl['N']), None))
    def coord_files(pattern, keys, group):
        seen = set()
        for f in sorted(glob.glob(os.path.join(PKG, pattern))):
            d = json.load(open(f)); lists = []
            if isinstance(d.get('g'), list): lists.append(('g', [d]))
            for kk in keys:
                if isinstance(d.get(kk), list): lists.append((kk, d[kk]))
            for kk, lst in lists:
                for j, x in enumerate(lst):
                    if not isinstance(x, dict) or not x.get('g'): continue
                    C = O.chi_from_coords(x['g'])
                    if C is None or C.tobytes() in seen: continue
                    seen.add(C.tobytes()); items.append((group, '%s:%s%d' % (os.path.basename(f), kk, j), C, x['g']))
    coord_files('data/p391/*.json', ('top', 'kills'), 'bound-p391')
    coord_files('data/p392/*.json', ('best', 'top', 'kills'), 'bound-p392')
    coord_files('out/p393/*.json', ('best', 'top', 'kills'), 'bound-p393')
    coord_files('data/ref/*.json', ('fails', 'cases'), 'ref')
    return items

t0 = time.time(); items = load_all(); log('states: %d %s' % (len(items), dict(collections.Counter(x[0] for x in items))))
rows = []
for gi, (group, name, C, g) in enumerate(items):
    want_plus = (C.shape[0] - 2) // 2 <= 8
    try:
        r = analyse(C, g, name, group, want_plus)
    except Exception as e:
        log('ERROR', group, name, repr(e)); continue
    rows.append(r)
    if gi % 200 == 0: log('  %d / %d  %.0f s' % (gi, len(items), time.time() - t0))
json.dump(rows, open(OUTJ, 'w'))
T = collections.Counter(); gaps = collections.defaultdict(collections.Counter)
for r in rows:
    G = r['group']
    T[(G, 'states')] += 1; T[(G, 'structural problems')] += r['struct'] > 0; T[(G, 'identity mismatches')] += (r['mism'] or 0)
    T[(G, 'identity not applicable')] += r['mism'] is None
    T[(G, 'game <= gP1 + R1 violated')] += r['gap1'] < 0; T[(G, 'game <= gPk + Rk violated')] += r['gapk'] < 0
    gaps[(G, 'first')][r['gap1']] += 1; gaps[(G, 'last')][r['gapk']] += 1
    T[(G, 'R1 > 0')] += r['R1'] > 0; T[(G, 'Rk > 0')] += r['Rk'] > 0; T[(G, 'min(R1,Rk) > 0')] += min(r['R1'], r['Rk']) > 0
    T[(G, 'gP1 + R1 > 0')] += r['gP1'] + r['R1'] > 0; T[(G, 'gPk + Rk > 0')] += r['gPk'] + r['Rk'] > 0
    T[(G, 'min(gP1+R1, gPk+Rk) > 0')] += min(r['gP1'] + r['R1'], r['gPk'] + r['Rk']) > 0
    ge, go = r['game_even_odd']
    T[(G, 'optimum needs an odd number of odd faces')] += go is not None and (ge is None or go < ge)
    T[(G, 'parity structure holds (even-opt = U0, odd-opt != U0 mod 2)')] += (ge is None or (ge - r['U0']) % 2 == 0) and (go is None or (go - r['U0']) % 2 == 1)
    if 'plus' in r:
        p = r['plus']; T[(G, 'L2+ tested')] += 1
        T[(G, 'L2+ exact form == game')] += p['exact'] == r['game']
        T[(G, 'L2+ authors form (mu2=1) == game')] += p['auth'] == r['game']
        T[(G, 'L2+ authors form > game')] += p['auth'] > r['game']
        T[(G, 'L2+ literal form < game (invalid)')] += p['literal'] < r['game']
        T[(G, 'L2+ states with extra P\' ports')] += p['extra_ppx'] > 0
for kk in sorted(T): log('%-14s %-52s %d' % (kk[0], kk[1], T[kk]))
for kk in sorted(gaps): log('gap %-14s %-6s %s' % (kk[0], kk[1], dict(sorted(gaps[kk].items()))))
for r in rows:
    if r['name'] in ('census#3240', 'census#3454', 'census#259'):
        log('named', r['name'], r['group'], 'k', r['k'], 'game', r['game'], 'gP1', r['gP1'], 'R1', r['R1'], 'gPk', r['gPk'], 'Rk', r['Rk'], r.get('plus'))
for r in rows:
    if r['gap1'] % 2 or r['gapk'] % 2: log('ODD GAP', r)
for r in rows:
    if 'plus' in r and r['plus']['auth'] != r['game']: log('L2+ authors form fails:', r['group'], r['name'], 'game', r['game'], r['plus']); break
for r in rows:
    if 'plus' in r and r['plus']['literal'] < r['game']: log('L2+ literal form below game:', r['group'], r['name'], 'game', r['game'], r['plus']); break
log('elapsed %.0f s' % (time.time() - t0))
