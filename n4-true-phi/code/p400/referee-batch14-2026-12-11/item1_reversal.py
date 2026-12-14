"""Item 1 (OWN): Theorem 1 (reversal).
 (a) own enumeration of uniform rank-3 chirotopes on 6 labels (3-term GP, vectorised) + independent realisation closure;
     for each, eps = +1/-1: face cycle (as edge set) of chi_rev equals the mirror of the face cycle of chi; also the full
     named key data (H names, ports) mirror under the derived position dictionary.
 (b) derive the label/name map of the reversal on a k = 10 grid by applying sigma(i) = N-1-i to every named 4-set;
     check it is uniform over faces and equals the claimed dictionary; map table keys; both tables invariant?
 (c) reverse real states (coordinates where present, else the census sign vector by the det identity) and compare own exact game,
     own U0 and the reviewed DP (oracle) between P and P^rev for eps = +1, -1.
usage: python3 item1_reversal.py PKG LOGFILE [census_every_oracle]"""
import sys, os, json, time, itertools, collections, glob, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import ownlib as O, oracle

PKG = sys.argv[1]; LOG = open(sys.argv[2], 'w'); EV = int(sys.argv[3]) if len(sys.argv) > 3 else 7
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 item1_reversal.py ' + ' '.join(sys.argv[1:]))
t0 = time.time()
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))

# ------------------------------------------------------------------ (a)
TRI = list(itertools.combinations(range(6), 3)); TI = {t: i for i, t in enumerate(TRI)}
def par(a, b, c):
    s = 1
    if a > b: s = -s
    if a > c: s = -s
    if b > c: s = -s
    return s
M = 1 << 20
bits = ((np.arange(M, dtype=np.uint32)[:, None] >> np.arange(20, dtype=np.uint32)) & 1).astype(np.int8)
X = (1 - 2 * bits)
def col(a, b, c): return par(a, b, c) * X[:, TI[tuple(sorted((a, b, c)))]]
ok = np.ones(M, dtype=bool)
# uniform rank-3 GP: for every x and every 4-set {a<b<c<d} of the rest, the three products
#   chi(x,a,b)chi(x,c,d), -chi(x,a,c)chi(x,b,d), chi(x,a,d)chi(x,b,c) are not all equal
for x in range(6):
    rest = [u for u in range(6) if u != x]
    for a, b, c, d in itertools.combinations(rest, 4):
        t1 = col(x, a, b) * col(x, c, d); t2 = -col(x, a, c) * col(x, b, d); t3 = col(x, a, d) * col(x, b, c)
        ok &= ~((t1 == t2) & (t2 == t3))
CH = [tuple(int(v) for v in row) for row in X[ok]]
log('(a) uniform rank-3 chirotopes on 6 labels (own 3-term GP enumeration): %d' % len(CH))
# independent: realisation closure (random generic configurations, closed under S6 x Z2^6)
rng = np.random.default_rng(14); seen = set()
for _ in range(3000):
    g = rng.normal(size=(6, 3))
    C = O.chi_from_coords(g.tolist())
    if C is None: continue
    seen.add(tuple(int(C[t]) for t in TRI))
clos = set()
for v in seen:
    if v in clos: continue
    for p in itertools.permutations(range(6)):
        w = [par(p[a], p[b], p[c]) * v[TI[tuple(sorted((p[a], p[b], p[c])))]] for a, b, c in TRI]
        for e in itertools.product((1, -1), repeat=6):
            clos.add(tuple(w[i] * e[a] * e[b] * e[c] for i, (a, b, c) in enumerate(TRI)))
log('(a) realisation closure of %d random configurations: %d sign vectors; equal to GP set: %s' % (len(seen), len(clos), clos == set(CH)))
def C6(v):
    C = np.zeros((6, 6, 6), dtype=np.int8)
    for s, (a, b, c) in zip(v, TRI):
        for (x, y, z), p in (((a, b, c), 1), ((b, c, a), 1), ((c, a, b), 1), ((b, a, c), -1), ((a, c, b), -1), ((c, b, a), -1)):
            C[x, y, z] = s * p
    return C
def cyc6(C): return {(u, v) for u, v in itertools.combinations(range(6), 2) if O.crossing(C, [x for x in range(6) if x not in (u, v)])}
# position names (from the set definitions with T = (2s-2,2s-1,2s,2t-1,2t,2t+1), resp. 2s-2..2s+3), as complement position sets
BPOS = {'ab': {0, 1, 3, 4}, 'ab1': {0, 1, 4, 5}, 'a1b': {1, 2, 3, 4}, 'a1b1': {1, 2, 4, 5},
        'Xlo': {2, 3, 4, 5}, 'Xup': {0, 3, 4, 5}, 'Ylo': {0, 1, 2, 5}, 'Yup': {0, 1, 2, 3}}
WPOS = {'a3': {0, 1, 3, 4}, 'a4': {0, 1, 4, 5}, 'b3': {1, 2, 3, 4}, 'b4': {1, 2, 4, 5}, 'Sl': {0, 1, 2, 3}, 'Su': {2, 3, 4, 5},
        'Xup': {0, 3, 4, 5}, 'Ylo': {0, 1, 2, 5}}
def names_on(cyc, POS):
    comp = {frozenset(set(range(6)) - set(e)) for e in cyc}
    return frozenset(n for n, q in POS.items() if frozenset(q) in comp)
def mirror_name_map(POS):
    inv = {frozenset(q): n for n, q in POS.items()}
    return {n: inv[frozenset(5 - p for p in q)] for n, q in POS.items()}
BMIR = mirror_name_map(BPOS); WMIR = mirror_name_map(WPOS)
log('(a) position-level mirror of names: blocks %s' % BMIR); log('    windows %s' % WMIR)
tal = collections.Counter(); ncyc = collections.Counter()
for v in CH:
    C = C6(v); cyc = cyc6(C); ncyc[len(cyc)] += 1
    mir = {(5 - j, 5 - i) for (i, j) in cyc}
    for eps in (1, -1):
        s = np.arange(5, -1, -1); Cr = (eps * C[np.ix_(s, s, s)]).astype(np.int8)     # chi_rev(a,b,c) = eps chi(5-a,5-b,5-c)
        # same as -eps chi(5-c,5-b,5-a) (odd permutation): assert on one entry
        assert Cr[0, 1, 2] == -eps * C[5 - 2, 5 - 1, 5 - 0]
        cr = cyc6(Cr)
        tal[(eps, 'cycle mirrored')] += (cr == mir)
        for POS, MIR, nm in ((BPOS, BMIR, 'B'), (WPOS, WMIR, 'W')):
            a = names_on(cyc, POS); b = names_on(cr, POS)
            tal[(eps, nm + ' names mirrored')] += (frozenset(MIR[x] for x in a) == b)
log('(a) cycle lengths over the %d chirotopes: %s' % (len(CH), dict(sorted(ncyc.items()))))
for k_, v in sorted(tal.items()): log('(a) eps=%+d %-22s %d / %d' % (k_[0], k_[1], v, len(CH)))

# ------------------------------------------------------------------ (b)
k = 10; N = 2 * k + 2; sig = lambda x: N - 1 - x
def image_face(f):
    if f[0] == 'W': return ('W', k - f[1])
    s, t = f[1]; return ('B', (k + 1 - t, k + 1 - s))
nmap = collections.defaultdict(set); lmap_ok = True
for f in O.face_list(k):
    fi = image_face(f)
    assert frozenset(map(sig, O.face_labels(f))) == frozenset(O.face_labels(fi))
    H, P = O.face_named_sets(f); H2, P2 = O.face_named_sets(fi)
    inv2 = {Q: n for n, Q in list(H2.items()) + list(P2.items())}
    for n, Q in list(H.items()) + list(P.items()):
        nmap[(f[0], n)].add(inv2.get(frozenset(map(sig, Q)), None))
log('(b) name map derived from sigma on a k = 10 grid (uniform over faces if each set has one element):')
for kk, v in sorted(nmap.items()): log('      %s %-5s -> %s' % (kk[0], kk[1], sorted(map(str, v))))
uniform = all(len(v) == 1 and None not in v for v in nmap.values())
NB = {n: next(iter(nmap[('B', n)])) for n in BPOS}; NW = {n: next(iter(nmap[('W', n)])) for n in WPOS}
log('(b) uniform: %s; equals the position-level mirror of (a): %s / %s' % (uniform, NB == BMIR, NW == WMIR))
# label map: X(s,t) -> ?, Y(s,t) -> ?, S(j) -> ?
lab_ok = collections.Counter()
for s in range(0, k + 1):
    for t in range(s + 2, k + 1):
        lab_ok['X(s,t)->Y(k+1-t,k-s)'] += frozenset(map(sig, O.Xset(s, t))) == O.Yset(k + 1 - t, k - s)
        lab_ok['n'] += 1
for j in range(1, k + 1):
    lab_ok['S(j)->S(k+1-j)'] += frozenset(map(sig, O.Sset(2 * j - 1, 2 * j + 1))) == O.Sset(2 * (k + 1 - j) - 1, 2 * (k + 1 - j) + 1)
log('(b) label map on k = 10: %s (X/Y pairs tested %d, singletons %d)' % (dict(lab_ok), lab_ok['n'], k))
def mapset(S, NM): return frozenset(NM[x] for x in S)
bad = 0; nself = 0; missing = 0
for key, v in bt.items():
    c, ports, pr = key; k2 = (c, mapset(ports, NB), mapset(pr, NB))
    if k2 not in bt: missing += 1; continue
    bad += bt[k2] != v; nself += k2 == key
log('(b) block table: %d keys, mirror key missing %d, value differs %d, self-mirror %d' % (len(bt), missing, bad, nself))
bad = 0; nself = 0; missing = 0
for key, v in wt.items():
    tile, sing, ports, pr, sl, su = key
    k2 = (mapset(tile, NW), mapset(sing, NW), mapset(ports, NW), mapset(pr, NW), su, sl)
    if k2 not in wt: missing += 1; continue
    bad += wt[k2] != v; nself += k2 == key
log('(b) window table: %d keys, mirror key missing %d, value differs %d, self-mirror %d' % (len(wt), missing, bad, nself))

# ------------------------------------------------------------------ (c)
L, I, bt0, wt0 = oracle.setup(PKG)
def compare(C, name, group, use_oracle, coordsrev=None):
    S = O.State(C); g = O.game(S, bt, wt); u = O.U0(S, bt, wt)
    out = dict(game=g, U0=u, ok=True)
    if use_oracle: out['rg'] = oracle.reviewed_game(C, L, I, bt0, wt0)[0]; out['ok'] &= out['rg'] == g
    for eps in (1, -1):
        Cr = O.reverse_chi(C, eps)
        if coordsrev is not None:
            Cc = O.chi_from_coords([[eps * O.exact(x) for x in p] for p in coordsrev[::-1]])
            out['coord_formula_agree'] = out.get('coord_formula_agree', True) and bool((Cc == Cr).all())
        Sr = O.State(Cr); gr = O.game(Sr, bt, wt); ur = O.U0(Sr, bt, wt)
        out['ok'] &= (gr == g and ur == u)
        if use_oracle:
            rr = oracle.reviewed_game(Cr, L, I, bt0, wt0)[0]; out['ok'] &= rr == g
        # structural: iso-B3 / c / ports mirror
        for f in S.faces:
            fi = ('W', S.k - f[1]) if f[0] == 'W' else ('B', (S.k + 1 - f[1][1], S.k + 1 - f[1][0]))
            if len(S.H[f]) != len(Sr.H[fi]) and f[0] == 'B': out['ok'] = False
            NM = NB if f[0] == 'B' else NW
            if mapset(S.ports[f], NM) != frozenset(Sr.ports[fi]): out['ok'] = False
            if mapset(S.H[f], NM) != frozenset(Sr.H[fi]): out['ok'] = False
            # partnerless <-> partnerless
            for nm, Q in S.ports[f].items():
                Q2 = Sr.ports[fi][NM[nm]]
                if (Q in S.shared) != (Q2 in Sr.shared): out['ok'] = False
    return out
tal = collections.Counter(); fails = []
def run_group(group, items, use_oracle_every):
    for i, (name, C, g) in enumerate(items):
        r = compare(C, name, group, use_oracle_every and i % use_oracle_every == 0, g)
        tal[(group, 'states')] += 1; tal[(group, 'all equal')] += r['ok']
        if use_oracle_every and i % use_oracle_every == 0: tal[(group, 'with oracle')] += 1
        if g is not None: tal[(group, 'coords reversed; signs = det identity')] += r.get('coord_formula_agree', False)
        tal[(group, 'k=%d' % ((C.shape[0] - 2) // 2))] += 1
        if not r['ok']: fails.append((group, name)); log('FAIL', group, name, r)
# census (sign vectors only; coordinates are not shipped)
cen = json.load(open(os.path.join(PKG, 'data/census385_states.json')))['kept']
items = []
for i, r in enumerate(cen):
    v = json.loads(r['chi']) if isinstance(r['chi'], str) else r['chi']
    items.append(('census#%d' % i, O.chi_from_vec(v, int(r['N'])), None))
run_group('census', items, EV)
log('census done %.0f s' % (time.time() - t0))
# census-type coordinate states: the P391b seed reservoir (k = 7, real, from bw369_stored)
res = json.load(open(os.path.join(PKG, 'data/seeds/w378_realA_N16_s13.json')))['reservoir']
items = []
for j, x in enumerate(res):
    C = O.chi_from_coords(x['g'])
    if C is not None: items.append(('reservoir%d' % j, C, x['g']))
run_group('seedres', items[::3], 1)
def coord_group(files, keys):
    items = []; seen = set()
    for f in files:
        d = json.load(open(f))
        lists = []
        if isinstance(d, dict) and isinstance(d.get('g'), list): lists.append(('g', [d]))
        for kk in keys:
            if isinstance(d, dict) and isinstance(d.get(kk), list): lists.append((kk, d[kk]))
        for kk, lst in lists:
            for j, x in enumerate(lst):
                if not isinstance(x, dict) or not x.get('g'): continue
                C = O.chi_from_coords(x['g'])
                if C is None: continue
                b = C.tobytes()
                if b in seen: continue
                seen.add(b); items.append(('%s:%s%d' % (os.path.basename(f), kk, j), C, x['g']))
    return items
run_group('p391', coord_group(sorted(glob.glob(os.path.join(PKG, 'data/p391/*.json'))), ('top', 'kills')), 1)
run_group('p392', coord_group(sorted(glob.glob(os.path.join(PKG, 'data/p392/*.json'))), ('best', 'top', 'kills')), 1)
run_group('p393', coord_group(sorted(glob.glob(os.path.join(PKG, 'out/p393/*.json'))), ('best', 'top', 'kills')), 3)
run_group('ref', coord_group(sorted(glob.glob(os.path.join(PKG, 'data/ref/*.json'))), ('fails', 'cases')), 2)
kl = json.load(open(os.path.join(PKG, 'data/p384/w384_abs_N14_s41.json')))
items = []; seen = set()
for j, x in enumerate(kl['kills']):
    if tuple(x['vec']) in seen: continue
    seen.add(tuple(x['vec'])); items.append(('kill%d' % j, O.chi_from_vec(x['vec'], kl['N']), None))
run_group('kill(abstract)', items, 1)
for kk in sorted(tal): log('(c) %-16s %-40s %d' % (kk[0], kk[1], tal[kk]))
log('(c) failures: %d' % len(fails))
log('elapsed %.0f s' % (time.time() - t0))
