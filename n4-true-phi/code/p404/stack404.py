"""P404 (d): stacking search. Prereg 2026-12-12 08:10 PT (math-lab/g1arch/prereg11.txt).
Objective: full game (reviewed DP I.game_dp of batch 10) on floating-point signs; every candidate with game >= 2 is re-signed exactly
(walk392.exact_signs on Fraction(float) coordinates) and re-scored with the reviewed DP and the referee's own exact game (ownlib).
usage: python p404/stack404.py SEED OP RSEED E OUT.json LOG
  SEED in K6, K6r, K9, K9r, S911, S911r   (r = reversed order of the vectors, eps = +1)
  OP   in replace (drop the first two vectors, search a new first pair), prepend (new first pair in front of all), both (new first and last pair)
"""
import sys, os, json, time, math, random
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..')
sys.path.insert(0, os.path.join(ROOT, 'p394')); import common394 as C
W = C.W; I = C.I; WK = C.WK
REF = os.path.join(ROOT, 'referee-batch14', 'referee-batch14-2026-12-11'); sys.path.insert(0, REF); import ownlib as O
PKG = os.path.join(ROOT, 'p400', 'batch14-review-2026-12-11')
bt_o, wt_o = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))

SEED, OP, RSEED, E, OUTJ, LOGF = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
F = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n'); F.flush()
log('# command: python p404/stack404.py ' + ' '.join(sys.argv[1:]))
log('# started %s' % time.strftime('%Y-%m-%d %H:%M:%S'))

def load_seed(name):
    rev = name.endswith('r') and not name.startswith('CERT:') or name.startswith('CERT:') and name.endswith(':r')
    base = name[:-2] if name.startswith('CERT:') and name.endswith(':r') else (name[:-1] if rev else name)
    if base == 'K6':
        d = json.load(open(os.path.join(ROOT, 'p398', 'out', 'kill398_k6.json'))); g = [[Fr(x) for x in p] for p in d['g']]
    elif base == 'K9':
        d = json.load(open(os.path.join(REF, 'certificates', 'kill_k9_game1_3dec.json'))); g = [[Fr(x) for x in p] for p in d['certs'][0]['g']]
    elif base.startswith('CERT:'):   # CERT:<path>:<index>  (a certs json; used for the P404b iteration on game-2 paths)
        _, path, idx = base.split(':'); d = json.load(open(os.path.join(ROOT, path))); g = [[Fr(x) for x in p] for p in d['certs'][int(idx)]['g']]
    elif base == 'S911':
        d = json.load(open(os.path.join(ROOT, 'p403', 'out', 'p401_certs.json'))); c = [c for c in d['certs'] if 's911' in c['src']][0]
        g = [[Fr(x) for x in p] for p in c['g']]
    else: raise SystemExit('unknown seed')
    if rev: g = g[::-1]
    return g

def unit(x): return x / np.linalg.norm(x)
def game_float(G):
    N = len(G); v = W.chi_vec_from_coords(G, C.tix(N))
    if v is None: return None
    chi = W.FastChi(N, v, C.tix(N)); S = I.build(chi); S['chi'] = chi; A = I.abstract(S)
    return int(I.game_dp(A, S['k'], W.BT, W.WT))
def game_exact(Gq):
    N = len(Gq); v = WK.exact_signs(Gq, C.tix(N))
    if v is None: return None, None
    chi = W.FastChi(N, v, C.tix(N)); S = I.build(chi); S['chi'] = chi; A = I.abstract(S)
    gr = int(I.game_dp(A, S['k'], W.BT, W.WT))
    Co = O.chi_from_coords(Gq); So = O.State(Co); go = int(O.game(So, bt_o, wt_o)); u0 = int(O.U0(So, bt_o, wt_o))
    return gr, dict(own=go, U0=u0)

g0 = load_seed(SEED); N0 = len(g0)
gq_exact, info0 = game_exact(g0); log('seed %s N %d exact game (reviewed) %s own %s U0 %s' % (SEED, N0, gq_exact, info0['own'], info0['U0']))
core = g0[2:] if OP == 'replace' else g0
coreF = np.array([[float(x) for x in p] for p in core]); coreF = np.array([unit(p) for p in coreF])
npair = 2 if OP == 'both' else 1
M = len(coreF)
def assemble(pairs):
    if OP == 'both': return np.vstack([pairs[0][0], pairs[0][1], coreF, pairs[1][0], pairs[1][1]])
    return np.vstack([pairs[0][0], pairs[0][1], coreF])
rng = random.Random(RSEED); nrng = np.random.default_rng(RSEED)
hist = {}; evals = 0; hits = []; seen_hits = set()
HITLEVEL = int(os.environ.get('HITLEVEL', '2')); HITCAP = int(os.environ.get('HITCAP', '30'))   # exact-verify and store at most HITCAP hits at or above HITLEVEL (plus any higher one)
def ev(pairs):
    global evals
    G = assemble(pairs); gm = game_float(G)
    if gm is None: return None
    evals += 1; hist[gm] = hist.get(gm, 0) + 1
    if gm >= HITLEVEL and (len(hits) < HITCAP or gm > max(h['game_float'] for h in hits)):
        Gq = [[Fr(float(x)) for x in p] for p in G]
        gr, inf = game_exact(Gq)
        key = tuple(tuple(str(x) for x in p) for p in Gq)
        if key not in seen_hits:
            seen_hits.add(key); hits.append(dict(game_float=gm, game_exact_reviewed=gr, own=inf, g=[[str(x) for x in p] for p in Gq]))
            log('HIT float game %d exact reviewed %s own %s at eval %d' % (gm, gr, inf, evals)); save()
    if evals % 5000 == 0: save()
    return gm
def rpair():
    r = rng.random()
    if r < 0.3: return unit(nrng.normal(size=3)), unit(nrng.normal(size=3))
    if r < 0.7:
        s = rng.choice((0.05, 0.3)); a = coreF[0] if rng.random() < 0.5 else coreF[-1]
        g1 = unit(a + s * nrng.normal(size=3)); return unit(g1 + s * nrng.normal(size=3)), g1
    a, b = rng.randrange(M), rng.randrange(M); s = rng.choice((0.05, 0.3))
    return unit(rng.choice((1, -1)) * coreF[a] + s * nrng.normal(size=3)), unit(rng.choice((1, -1)) * coreF[b] + s * nrng.normal(size=3))
def mutate(pairs):
    out = [list(p) for p in pairs]; i = rng.randrange(npair); m = rng.random()
    if m < 0.85:
        j = rng.randrange(2); sc = rng.choice((0.02, 0.1, 0.4)); out[i][j] = unit(out[i][j] + sc * nrng.normal(size=3))
    elif m < 0.95:
        j = rng.randrange(2); out[i][j] = -out[i][j]
    else: out[i] = [out[i][1], out[i][0]]
    return [tuple(p) for p in out]
def save():
    json.dump(dict(seed=SEED, op=OP, rseed=RSEED, E=E, evals=evals, hist={str(k): v for k, v in sorted(hist.items())},
                   best=best[0], best_g=[[float(x) for x in p] for p in assemble(best[1])] if best[1] else None, hits=hits,
                   seed_game=gq_exact), open(OUTJ, 'w'))
best = (None, None); starts = []; t0 = time.time()
nst = max(8, E // 4)
while evals < nst:
    pr = [rpair() for _ in range(npair)]; r = ev(pr)
    if r is None: continue
    starts.append((r, pr))
    if best[0] is None or r > best[0]: best = (r, pr)
starts.sort(key=lambda z: -z[0]); nch = 4; per = max(1, (E - evals) // nch); T0 = 0.3
for c in range(nch):
    r, pr = starts[c % len(starts)]; stop = evals + per
    while evals < stop:
        p2 = mutate(pr); r2 = ev(p2)
        if r2 is None: continue
        if r2 >= r or rng.random() < math.exp((r2 - r) / T0):
            r, pr = r2, p2
            if r > best[0]: best = (r, pr)
save()
log('done: evals %d  time %.1f s  best float game %s  hist %s  hits(game>=2) %d' % (evals, time.time() - t0, best[0], dict(sorted(hist.items())), len(hits)))
# exact check of the best state
Gq = [[Fr(float(x)) for x in p] for p in assemble(best[1])]; gr, inf = game_exact(Gq)
log('best state exact: reviewed %s own %s' % (gr, inf))
json.dump(json.load(open(OUTJ)) | dict(best_exact_reviewed=gr, best_exact_own=inf), open(OUTJ, 'w'))
