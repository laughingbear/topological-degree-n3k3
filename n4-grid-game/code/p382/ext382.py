"""P382 (4): for realised undecided radius-2 contexts (ctx382), prepend/append random real vectors (4 per side, i.e. two more windows each
side) to get a full path; compute every window key exactly (rlib10, exact signs) and the EXACT full-chain change of the centre window when
its port is priced (window table, brute force over all mu).  If both -1 and +1 occur with the same 5-window key context, the end-window
status is genuinely non-local for real paths.
usage: python3 ext382.py TABLES_DIR REF10_CODE CTX.json OUT.json LOG NWIT NEXT SEED"""
import sys, os, json, itertools, random, collections, time
import numpy as np
from fractions import Fraction as Fr
tabdir, code10, ctxf, outj, logf, NW, NE, SEED = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8])
sys.path.insert(0, code10)
import rlib10 as L
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
WT = {}
for k, v in json.load(open(os.path.join(tabdir, 'own_window_table.json'))):
    WT[(frozenset(k[0]), frozenset(k[1]), frozenset(k[2]), frozenset(k[3]), k[4], k[5])] = Fr(v)
def key_of(c6):
    d = L.face_data6(c6, 'W'); names = {v[0] for v in d['H'].values()}
    return (frozenset(x for x in names if x[0] in 'ab'), frozenset(x for x in names if x[0] == 'S'), frozenset(L.WIN_PORT[e][0] for e in d['ports']))
def chainF(keys, pr_at=None, port=None):
    n = len(keys)                    # windows W(1)..W(n), n = k - 1; sigma_l(1) = 1, sigma_u(n) = 1
    best = None
    for bits in itertools.product((0, 1), repeat=n - 1):
        v = 0
        for j, K in enumerate(keys):
            sl = 1 if j == 0 else bits[j - 1]; su = 1 if j == n - 1 else 1 - bits[j]
            pr = frozenset([port]) if j == pr_at else frozenset()
            v += WT[(K[0], K[1], K[2], pr, sl, su)]
        best = v if best is None else min(best, v)
    return best
C = json.load(open(ctxf)); wits = [r for r in C['rows'] if 'coords' in r and len(r.get('recheck_vals', [])) > 1]
P('realised undecided witnesses available:', len(wits))
rng = np.random.default_rng(SEED); tal = collections.Counter(); out = []; t0 = time.time()
for wi, r in enumerate(wits[:NW]):
    G = np.array(r['coords']); vals = collections.Counter(); ctxs = set()
    for e in range(NE):
        left = rng.normal(size=(4, 3)); right = rng.normal(size=(4, 3))
        g = np.vstack([left, G, right])          # labels: 0..3 new, 4..17 segment, 18..21 new; N = 22, k = 10, windows W(1)..W(9)
        try:
            chi = L.Chi.from_coords([tuple(float(x) for x in v) for v in g])
        except ValueError:
            continue
        N = len(g); k = (N - 2) // 2
        keys = [key_of(chi.restrict(list(L.T_of(2 * s - 1, 2 * s + 2)))) for s in range(1, k)]
        # segment windows: segment label 2j (j = 0..4) = global label 4 + 2j = 2s - 2  ->  s = 3 + j; centre j = 2 -> s = 5 (index 4)
        ctx = tuple(keys[2:7]); ctxs.add(ctx)
        d = chainF(keys, 4, r['port']) - chainF(keys)
        vals[int(d)] += 1
    same_ctx = len(ctxs) == 1
    tal['witnesses'] += 1; tal['context unchanged by extension' if same_ctx else 'context CHANGED (bug?)'] += 1
    if len(vals) > 1: tal['both values occur (non-local)'] += 1
    else: tal['single value %s' % list(vals)[0]] += 1
    out.append(dict(centre=r['centre'], port=r['port'], vals=dict(vals)))
for kk, v in sorted(tal.items()): P('%-40s %d' % (kk, v))
json.dump(dict(argv=sys.argv, tally=dict(tal), rows=out), open(outj, 'w'))
P('elapsed %.0f s' % (time.time() - t0))
