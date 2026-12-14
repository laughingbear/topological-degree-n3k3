"""Item 1 / item 4 (OWN): exact recheck of the game-2/3 paths (P404) and the game-1 paths (P401, K6, K9 cert 0).
For each path: exact chirotope from the stored rational coordinates (genericity: every 3x3 determinant nonzero), U, winding,
the reviewed game DP (oracle) on the path, its reversal, its mirror image and the reversed mirror image, U0 (oracle tables,
tau = 0, brute force over mu), the isolated B3 blocks, and OWN parity LP: exact feasible eta (lower bound) and exact dual bound
(upper bound, independent of Proposition R and of the game).
usage: python code/item1_paths.py TAG FILE[:index|:all|:sampleN] ...     (from the zip root)"""
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib15 import *
TAG = sys.argv[1]
log = logger(os.path.join(ROOT, 'out', 'item1_%s.log' % TAG))
log('# command: python code/item1_paths.py ' + ' '.join(sys.argv[1:]))
rows = []
def one(fn, idx):
    G, meta = load_path(os.path.join(ROOT, fn), idx); N = len(G); k = (N - 2) // 2
    t, mn = chirotope(G)
    P = crossing_pairs(G); U = len(P); w = -sum(io for _, _, io in P)
    games = {}
    for nm, GG in (('path', G), ('rev', reverse_path(G)), ('mirror', mirror_path(G)), ('rev+mirror', reverse_path(mirror_path(G)))):
        tt, _ = chirotope(GG); gv, A = game_oracle(tt, N); games[nm] = gv
        if nm == 'path': A0 = A
    U0 = U0_oracle(A0, k)
    iso = sorted(((f[0] + 1) // 2, f[1] // 2) for f, fa in A0.items() if fa['kind'] == 'B' and fa['c'] == 3
                 and all(Q is None for Q in fa['ports'].values()))
    hexa = sorted(((f[0] + 1) // 2, f[1] // 2) for f, fa in A0.items() if fa['kind'] == 'B' and fa['c'] == 3 and not fa['ports'])
    lp = parity_lp(G)
    r = dict(file=fn, idx=idx, N=N, k=k, k2=k * k, min_norm_det=mn, U=U, w=w, games=games, U0=U0, iso_B3=iso, portfree_B3=hexa,
             stored_game=meta.get('game'), lp_float=lp['lp_float'], lp_lower=str(lp['lower']), lp_upper=str(lp['upper']),
             eta_feasible=lp['eta_feasible'])
    rows.append(r)
    log('%s[%s] k %d N %d | generic (min |det|/norms %.2e) | U %d w %d | game path/rev/mirror/rev+mirror %s | U0 %d | stored game %s | '
        'own parity LP: float %.6f, exact eta %s (feasible %s), exact dual bound %s  => Phi_P %s | iso B3 %s%s'
        % (fn, idx, k, N, mn, U, w, '/'.join(str(games[x]) for x in ('path', 'rev', 'mirror', 'rev+mirror')), U0, meta.get('game'),
           lp['lp_float'], lp['lower'], lp['eta_feasible'], lp['upper'],
           ('= %s = k^2 %+d' % (lp['lower'], lp['lower'] - k * k)) if lp['lower'] == lp['upper'] else 'in [%s, %s]' % (lp['lower'], lp['upper']),
           iso, (' | port-free B3 %s' % hexa) if hexa else ''))
t0 = time.time()
for spec in sys.argv[2:]:
    fn, _, sel = spec.partition(':')
    full = os.path.join(ROOT, fn)
    if fn.endswith('.jsonl'): n = sum(1 for l in open(full) if l.strip())
    else:
        d = json.load(open(full)); n = len(d['certs']) if 'certs' in d else 1
    if sel == '' : idxs = [None]
    elif sel == 'all': idxs = list(range(n))
    elif sel.startswith('sample'):
        m = int(sel[6:]); idxs = sorted(set([0, n - 1] + random.Random(15).sample(range(n), min(m, n))))
    else: idxs = [int(sel)]
    for i in idxs: one(fn, i)
log('summary over %d paths (%.0f s):' % (len(rows), time.time() - t0))
by = {}
for r in rows:
    key = (r['k'],)
    g = set(r['games'].values()); by.setdefault(key, []).append(r)
for (k,), rs in sorted(by.items()):
    gs = sorted({v for r in rs for v in r['games'].values()}); u0 = sorted({r['U0'] for r in rs})
    ph = sorted({(r['lp_lower'], r['lp_upper']) for r in rs})
    log('  k %d: %d paths; game values (all four orientations) %s; U0 %s; game == U0 on %d; stored game == game on %d/%d; '
        'Phi_P exact [lower, upper] %s; min |det|/norms %.2e'
        % (k, len(rs), gs, u0, sum(r['U0'] == r['games']['path'] for r in rs),
           sum(str(r['stored_game']) == str(r['games']['path']) for r in rs if r['stored_game'] is not None),
           sum(r['stored_game'] is not None for r in rs), ph, min(r['min_norm_det'] for r in rs)))
json.dump(rows, open(os.path.join(ROOT, 'out', 'item1_%s.json' % TAG), 'w'), indent=0)
