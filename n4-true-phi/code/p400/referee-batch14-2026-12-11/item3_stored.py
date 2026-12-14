"""Item 3 (OWN): every stored walk state ('best', 'top', 'kills') in out/p391 (w391b_*), out/p392 (w392_*), out/p393:
exact signs from 'g' (exact rationals of the stored floats), own U0 and own exact game; compare with the recorded values
('mode' exact / exact_big: must be equal; 'ub': recorded value is an upper bound, must be >= exact).  Also the reviewed DP
(oracle) on every distinct sign vector, the post-hoc exact392 outputs, and distinct sign vectors with exact game 0 per k.
usage: python3 item3_stored.py PKG OUT.json LOG"""
import sys, os, json, glob, time, collections, hashlib
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import ownlib as O, oracle
PKG, OUTJ, LOGF = sys.argv[1], sys.argv[2], sys.argv[3]
LOG = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 item3_stored.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
L, I, bt0, wt0 = oracle.setup(PKG)
t0 = time.time()
files = sorted(glob.glob(os.path.join(PKG, 'out/p391/w391b_*.json'))) + sorted(glob.glob(os.path.join(PKG, 'out/p392/w392_*.json'))) \
    + sorted(glob.glob(os.path.join(PKG, 'out/p393/w393_*.json')))
# out/p391 vs data/p391 / out/p392 vs data/p392: same bytes?
for f in files:
    b = os.path.basename(f)
    for alt in ('data/p391/' + b, 'data/p392/' + b):
        a = os.path.join(PKG, alt)
        if os.path.exists(a):
            log('file %s: out/ and %s identical: %s' % (b, alt, open(a, 'rb').read() == open(f, 'rb').read()))
cache = {}; rows = []; T = collections.Counter(); zero_by_k = collections.defaultdict(set); pos = []
for f in files:
    d = json.load(open(f)); b = os.path.basename(f)
    for lst in ('best', 'top', 'kills'):
        for j, x in enumerate(d.get(lst, []) or []):
            if not x.get('g'): T[('no coordinates', lst)] += 1; continue
            C = O.chi_from_coords(x['g'])
            if C is None: T['zero determinant'] += 1; log('ZERO DET', b, lst, j); continue
            key = C.tobytes()
            if key not in cache:
                S = O.State(C); g = O.game(S, bt, wt); u = O.U0(S, bt, wt)
                rg = oracle.reviewed_game(C, L, I, bt0, wt0)[0]
                cache[key] = (g, u, rg, S.k)
            g, u, rg, k = cache[key]
            rec_g, rec_u, mode = int(x['game']), int(x['U0']), x.get('mode')
            # float signs as the walk would have used them (normalised floats), for the record
            G = np.asarray(x['g'], float); G = G / np.linalg.norm(G, axis=1)[:, None]
            r = dict(file=b, list=lst, j=j, k=k, mode=mode, rec_game=rec_g, rec_U0=rec_u, game=g, U0=u, oracle=rg)
            rows.append(r)
            T[(b[:5], 'k=%d' % k, 'entries')] += 1
            T[(b[:5], 'k=%d' % k, 'own == oracle')] += g == rg
            T[(b[:5], 'k=%d' % k, 'U0 == recorded')] += u == rec_u
            if mode == 'ub':
                T[(b[:5], 'k=%d' % k, 'ub entries')] += 1
                T[(b[:5], 'k=%d' % k, 'ub: exact <= recorded bound')] += g <= rec_g
                T[(b[:5], 'k=%d' % k, 'ub: exact == recorded bound')] += g == rec_g
            else:
                T[(b[:5], 'k=%d' % k, 'exact-mode entries')] += 1
                T[(b[:5], 'k=%d' % k, 'exact-mode: game == recorded')] += g == rec_g
                if g != rec_g: log('MISMATCH', r)
            if g > 0: pos.append(r); log('POSITIVE GAME (kill)', r)
            if g == 0: zero_by_k[k].add(key)
for kk in sorted(T, key=str): log('%-60s %d' % (str(kk), T[kk]))
log('distinct sign vectors stored: %d' % len(cache))
for k in sorted(zero_by_k): log('k = %d: distinct sign vectors with exact game 0 among stored states: %d' % (k, len(zero_by_k[k])))
by = collections.defaultdict(lambda: collections.Counter())
for r in rows: by[(r['file'][:4], r['k'])][(r['game'], r['U0'])] += 1
for kk in sorted(by): log('  %s k=%d (exact game, U0) over stored entries: %s' % (kk[0], kk[1], dict(sorted(by[kk].items()))))
# per-file: distinct game-0 sign vectors and coordinate sets
for f in files:
    d = json.load(open(f)); b = os.path.basename(f); sv = set(); cs = set(); n0 = 0
    for lst in ('best', 'top'):
        for x in d.get(lst, []) or []:
            if not x.get('g'): continue
            C = O.chi_from_coords(x['g']); key = C.tobytes()
            if cache[key][0] == 0:
                sv.add(key); cs.add(json.dumps(x['g'])); n0 += 1
    rec = {kk: d.get(kk) for kk in ('distinct_game0', 'distinct_U0pos', 'maxgame', 'maxU0', 'nkills', 'steps') if kk in d}
    if 'distinct_game0' in rec and isinstance(rec['distinct_game0'], (list, dict)): rec['distinct_game0'] = len(rec['distinct_game0'])
    if 'distinct_U0pos' in rec and isinstance(rec['distinct_U0pos'], (list, dict)): rec['distinct_U0pos'] = len(rec['distinct_U0pos'])
    log('%s: stored entries at exact game 0: %d; distinct coordinate sets %d; distinct sign vectors %d; recorded %s' % (b, n0, len(cs), len(sv), rec))
# post-hoc exact392 outputs: results[i] belongs to the i-th 'best' entry with mode 'ub' and recorded game 0 of the walk file
ex_tot = collections.Counter()
for f in sorted(glob.glob(os.path.join(PKG, 'out/p392/w392_*.json'))):
    b = os.path.basename(f); ef = os.path.join(PKG, 'out/p392', b.replace('w392_', 'ex392_'))
    d = json.load(open(f)); todo = [x for x in d['best'] if x.get('mode') == 'ub' and int(x['game']) == 0]
    if not os.path.exists(ef):
        log('%s: %d stored ub-0 best states; NO exact392 output shipped' % (b, len(todo))); ex_tot['ub0 states without shipped exact392'] += len(todo); continue
    e = json.load(open(ef)); res = e['results']; agree = collections.Counter()
    for x, r in zip(todo, res):
        C = O.chi_from_coords(x['g']); g, u = cache[C.tobytes()][:2]
        agree['game same' if r.get('game') == g else 'game DIFF'] += 1; agree['U0 same' if r.get('U0') == u else 'U0 DIFF'] += 1
        agree[('own exact', g)] += 1
    log('%s: %d ub-0 best states, %d exact392 results; %s; shipped summary %s' % (b, len(todo), len(res), dict(agree), e['summary']['game_hist']))
    ex_tot['ub0 states checked by exact392'] += len(res)
log('exact392 coverage: %s' % dict(ex_tot))
json.dump(rows, open(OUTJ, 'w'))
log('positive exact games (kills): %d; elapsed %.0f s' % (len(pos), time.time() - t0))
