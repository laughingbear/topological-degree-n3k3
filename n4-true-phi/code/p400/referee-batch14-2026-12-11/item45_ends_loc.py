"""Items 4, 5 and 6a/6c (OWN).
 (5) location of isolated B3 on the census (+ kill states) by position R / C / K / I and by ports on the cycle;
     structural lemma check: a port is partnerless iff it is Xup in row 1 (B(1,t), W(1)) or Ylo in column k (B(s,k), W(k-1));
     consequence: an isolated B3 off row 1 / column k has no port on its cycle.
     check_ce391 numbers on x2_clean_k7 (decimal-exact and float-exact readings), own radius-2 matching (Chebyshev <= 2, sink classes
     all / R + B1), free units needed.
 (4) D, X, L end laws (endlaws.py) on x2_clean_k7, census#3454, census#3240, every census state, kill, bound and ref states;
     compare with the shipped ends394 values state by state.
 (6a/6c) R1, Rk on census#3240 and kill states; G_row / G_col and their row / column chains on census#3454.
usage: python3 item45_ends_loc.py PKG OUT.json LOG"""
import sys, os, json, glob, time, collections, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import ownlib as O, endlaws as E
PKG, OUTJ, LOGF = sys.argv[1], sys.argv[2], sys.argv[3]
LOG = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 item45_ends_loc.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
t0 = time.time()

def boundary_port(f, nm, k):
    if nm == 'Xup' and ((f[0] == 'B' and f[1][0] == 1) or f == ('W', 1)): return True
    if nm == 'Ylo' and ((f[0] == 'B' and f[1][1] == k) or f == ('W', k - 1)): return True
    return False

def G_row_col(S):
    k = S.k
    rowof = lambda f: f[1] if f[0] == 'W' else f[1][0]
    Xv = [v for v in S.vars if v[0] == 'P' and len({rowof(f) for f in S.owners[v[1]]}) == 2]
    Yv = [v for v in S.vars if v[0] == 'P' and len({rowof(f) for f in S.owners[v[1]]}) == 1]
    fx = {v: 0 for v in Xv}; fx.update({('mu', s): 1 for s in range(2, k)})
    rows = collections.defaultdict(list)
    for f in S.faces: rows[rowof(f)].append(f)
    Rs = [O.game(S, bt, wt, fx, faces=rows[s]) for s in sorted(rows)]
    Grow = O.game(S, bt, wt, fx)
    fy = {v: 0 for v in Yv}; fy.update({('mu', s): 0 for s in range(2, k)})
    colof = lambda f: f[1] + 1 if f[0] == 'W' else f[1][1]
    cols = collections.defaultdict(list)
    for f in S.faces: cols[colof(f)].append(f)
    Cs = [O.game(S, bt, wt, fy, faces=cols[t]) for t in sorted(cols, reverse=True)]
    Gcol = O.game(S, bt, wt, fy)
    return Grow, Rs, Gcol, Cs

# --------------------------------------------------------------- load
cen = json.load(open(os.path.join(PKG, 'data/census385_states.json')))['kept']
real = set(json.load(open(os.path.join(PKG, 'data/census_real_idx.json')))['idx'])
items = []
for i, r in enumerate(cen):
    v = json.loads(r['chi']) if isinstance(r['chi'], str) else r['chi']
    items.append(('census', 'census#%d' % i, O.chi_from_vec(v, int(r['N'])), i in real))
kl = json.load(open(os.path.join(PKG, 'data/p384/w384_abs_N14_s41.json'))); seen = set()
for j, x in enumerate(kl['kills']):
    if tuple(x['vec']) in seen: continue
    seen.add(tuple(x['vec'])); items.append(('kill', 'kill#%d' % len(seen), O.chi_from_vec(x['vec'], kl['N']), False))
def coord_items(group, pattern, keys):
    seen = set(); out = []
    for f in sorted(glob.glob(os.path.join(PKG, pattern))):
        d = json.load(open(f)); b = os.path.basename(f); lists = []
        if isinstance(d.get('g'), list): lists.append(('', [d]))
        for kk in keys:
            if isinstance(d.get(kk), list): lists.append((kk, d[kk]))
        for kk, lst in lists:
            for j, x in enumerate(lst):
                if not isinstance(x, dict) or not x.get('g'): continue
                C = O.chi_from_coords(x['g'])
                if C is None or C.tobytes() in seen: continue
                seen.add(C.tobytes()); out.append((group, ('%s:%s%d' % (b, kk, j)) if kk else b, C, True))
    return out
items += coord_items('bound', 'data/p391/w391b_*.json', ('top', 'kills'))
items += coord_items('bound', 'data/p392/w392_*.json', ('best',))
items += coord_items('bound93', 'out/p393/w393_*.json', ('best', 'top'))
items += coord_items('ref', 'data/ref/*.json', ('fails', 'cases'))
log('states: %s' % dict(collections.Counter(x[0] for x in items)))

# --------------------------------------------------------------- shipped ends394 values
theirs = {}
for p in ('ends394_part0.json', 'ends394_part1.json'):
    for r in json.load(open(os.path.join(PKG, 'out/p394', p)))['rows']: theirs[(r['group'], r['name'])] = r

T = collections.Counter(); loc = collections.Counter(); locsub = collections.Counter(); rows = []
cmpc = collections.Counter(); xmin = {}
for group, name, C, isreal in items:
    S = O.State(C); k = S.k
    # structural lemma: partnerless <=> boundary port
    for f in S.faces:
        for nm, Q in S.ports[f].items():
            T['ports on cycles'] += 1
            T['partnerless == boundary port (lemma)'] += ((Q not in S.shared) == boundary_port(f, nm, k))
    L = E.laws(S, bt, wt)
    if group in ('census', 'kill'):
        u0 = O.U0(S, bt, wt); T['Lemma 1 U0 formula == own U0'] += (L['U0_lemma1'] == u0); T['Lemma 1 checked'] += 1
    for st, pos, sub in L['iso']:
        loc[(group, pos)] += 1; locsub[(group, pos, sub)] += 1
        if group == 'census': loc[('census-k%d' % k, pos)] += 1
    g = 'census-real' if (group == 'census' and isreal) else group
    for law in ('D_row', 'D_col', 'X_row', 'X_col', 'L_row', 'L_col'):
        v = L[law]
        if v is None: continue
        T[(g, law, 'tested')] += 1; T[(g, law, 'fails')] += v < 0; T[(g, law, 'tight')] += v == 0
        if v < 0: xmin[(g, law)] = min(xmin.get((g, law), 0), v)
    T[(g, '(L_iso) fails')] += L['Liso'] < 0; T[(g, '(L_iso) tight')] += L['Liso'] == 0
    if L['Liso'] == 0:
        T[(g, '(L_iso)-tight: D slack (0,0)')] += (L['D_row'] == 0 and L['D_col'] == 0)
        T[(g, '(L_iso)-tight: X slack (1,1)')] += (L['X_row'] == 1 and L['X_col'] == 1)
        T[(g, '(L_iso)-tight: iso B3 at both ends')] += (any(p in ('R', 'K') for _, p, _ in L['iso']) and any(p in ('C', 'K') for _, p, _ in L['iso']))
    if L['nI']: T[(g, 'states with interior iso B3')] += 1
    # compare with shipped
    tg = {'census': 'census', 'kill': 'kill', 'bound': 'bound', 'ref': 'ref'}.get(group)
    t = theirs.get((tg, name)) if tg else None
    if t is not None:
        same = (Fr(t['D_row']) == L['D_row'] and Fr(t['D_col']) == L['D_col'] and Fr(t['L_row']) == L['L_row'] and Fr(t['L_col']) == L['L_col']
                and t.get('X_row') == L['X_row'] and t.get('X_col') == L['X_col'] and t['n3iso'] == L['n3iso'] and t['net'] == L['net'])
        cmpc[(group, 'same' if same else 'DIFF')] += 1
        if not same and cmpc[(group, 'DIFF')] <= 3: log('DIFF vs shipped', group, name, {kk: (t.get(kk), str(L[kk])) for kk in ('D_row', 'D_col', 'X_row', 'X_col', 'L_row', 'L_col', 'n3iso', 'net')})
    elif tg:
        cmpc[(group, 'not in shipped')] += 1
    if name in ('census#3454', 'census#3240', 'x2_clean_k7.json') or (group == 'kill' and name == 'kill#1'):
        Gr, Rs, Gc, Cs = G_row_col(S)
        g0 = O.game(S, bt, wt)
        log('NAMED %s (%s, k=%d): game %d U0 %d n3iso %d net %d (L_iso) slack %d iso %s' % (name, group, k, g0, O.U0(S, bt, wt), L['n3iso'], L['net'], L['Liso'], L['iso']))
        log('    D_row %s D_col %s | X_row %s X_col %s | L_row %s L_col %s' % (L['D_row'], L['D_col'], L['X_row'], L['X_col'], L['L_row'], L['L_col']))
        log('    G_row %d row chains %s | G_col %d column chains (t = k..) %s' % (Gr, Rs, Gc, Cs))
    if group == 'census' and int(name.split('#')[1]) % 7 == 0:
        Gr, Rs, Gc, Cs = G_row_col(S); g0 = int(cen[int(name.split('#')[1])]['game'])
        T[('census sample 1/7', 'G_row >= game')] += Gr >= g0; T[('census sample 1/7', 'G_col >= game')] += Gc >= g0
        T[('census sample 1/7', 'states')] += 1; T[('census sample 1/7', 'min(G_row,G_col) > 0')] += min(Gr, Gc) > 0
for kk in sorted(T, key=str): log('%-75s %d' % (str(kk), T[kk]))
for kk in sorted(xmin, key=str): log('min slack where failing %s: %s' % (kk, xmin[kk]))
log('compare with shipped ends394 rows: %s' % dict(cmpc))
log('(5) isolated B3 by position (R row 1, C column k, K corner, I interior):')
for kk in sorted(loc, key=str): log('    %-30s %d' % (str(kk), loc[kk]))
log('(5) by position and ports on the cycle:')
for kk in sorted(locsub, key=str):
    if kk[0] in ('census', 'kill'): log('    %-40s %d' % (str(kk), locsub[kk]))

# --------------------------------------------------------------- check_ce391 (x2_clean_k7)
d = json.load(open(os.path.join(PKG, 'data/ref/x2_clean_k7.json')))
Cdec = O.chi_from_coords([[Fr(x) for x in p] for p in d['g']])               # decimal-exact
Cbin = O.chi_from_coords([[Fr(float(x)) for x in p] for p in d['g']])        # float-exact (as common394 reads it)
G = np.array([[float(x) for x in p] for p in d['g']]); G /= np.linalg.norm(G, axis=1)[:, None]
fl = np.zeros_like(Cdec); N = len(G)
for a, b, c in itertools.combinations(range(N), 3):
    s = 1 if np.linalg.det(G[[a, b, c]]) > 0 else -1
    for (x, y, z), p in (((a, b, c), 1), ((b, c, a), 1), ((c, a, b), 1), ((b, a, c), -1), ((a, c, b), -1), ((c, b, a), -1)): fl[x, y, z] = s * p
dets = [abs(np.linalg.det(G[list(t)])) for t in itertools.combinations(range(N), 3)]
log('(1c) x2_clean_k7: N %d, %d determinants; decimal-exact none zero: %s; decimal-exact == float-exact: %s; == float64: %s; min |det| (normalised) %.2e'
    % (N, len(dets), Cdec is not None, bool((Cdec == Cbin).all()), bool((Cdec == fl).all()), min(dets)))
S = O.State(Cdec); L = E.laws(S, bt, wt); k = S.k
log('(1c) k %d U0 %d n3iso %d iso %s (L_iso) slack %d' % (k, O.U0(S, bt, wt), L['n3iso'], L['iso'], L['Liso']))
# own radius-2 matching: demands = iso B3 + run demands (at the run's first window); sinks with unit copies; Chebyshev <= 2
runs, es = E.runs_and_e(S, bt, wt)
dem = [st for st, _, _ in L['iso']]
for ss, e in zip(runs, es):
    if e > 0: dem += [(ss[0], ss[0] + 1)] * e
sinks = []
for f in S.faces:
    if f[0] == 'B':
        c = len(S.H[f])
        if c == 1: sinks.append(('B1', [f[1]], 1))
        if c == 0: sinks.append(('B0', [f[1]], 2))
for ss, e in zip(runs, es):
    if e < 0: sinks.append(('R', [(s, s + 1) for s in ss], -e))
log('(1c) sinks: %s' % sinks)
def need_free(types, radius=2):
    copies = [(ty, cells) for ty, cells, w in sinks if ty in types for _ in range(w)]
    adj = [[i for i, (ty, cells) in enumerate(copies) if any(max(abs(q[0] - p[0]), abs(q[1] - p[1])) <= radius for q in cells)] for p in dem]
    match = {}
    def aug(a, seen):
        for v in adj[a]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen): match[v] = a; return True
        return False
    m = sum(aug(a, set()) for a in range(len(dem)))
    return len(dem) - m
log('(1c) own radius-2 matching: free units needed, all sink types %d; R + B1 only %d; (unbounded radius, all types) %d'
    % (need_free(('R', 'B1', 'B0')), need_free(('R', 'B1')), need_free(('R', 'B1', 'B0'), 99)))
log('elapsed %.0f s' % (time.time() - t0))
