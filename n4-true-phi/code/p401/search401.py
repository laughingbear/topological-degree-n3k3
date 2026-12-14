# P401 (from P400): hits written at once to OUT.hits.jsonl; checkpoint json every 300 s; cache cap 20,000.
# P400: copy of the batch-14 referee search.py; only change: hit = new best exact game (HIT_T start), no stop at 20 hits.
"""Own adversarial search on real paths (annealing on coordinates).  Objectives:
  game   : maximise game + 0.15 U0 (look for exact game > 0)
  X      : minimise min(X_row, X_col) slack of the cross law (look for a violation < 0)
  oddgap : look for an odd peeling gap (score = 2 * [gap odd] + [optimum needs an odd number of odd faces] - 0.05 * gap)
Signs during the walk are float (normalised vectors, |det| > 1e-9 required); every reported hit is re-signed with exact rationals
and recomputed.  Seeds: coordinate lists from json files (keys best/top/fails/cases/reservoir or 'g'), filtered to N vectors
(or N-2 vectors, then 2 points are inserted at a random place).
usage: python3 search.py PKG OBJ N SECONDS SEED OUT.json LOG SEEDFILE[,SEEDFILE...] [min_seed_game]"""
import sys, os, json, time, math, random, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
sys.path.insert(0, os.path.join(HERE, '..', 'p400', 'referee-batch14-2026-12-11'))
import ownlib as O, endlaws as E

PKG, OBJ, N, SECS, SEED, OUTJ, LOGF, SEEDF = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), sys.argv[6], sys.argv[7], sys.argv[8]
MINSG = float(sys.argv[9]) if len(sys.argv) > 9 else -1e9
HIT_T = int(sys.argv[10]) if len(sys.argv) > 10 else 0   # P400: hit = exact game > best so far (start HIT_T)
BESTHIT = [HIT_T]
LOG = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 search.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
rng = random.Random(SEED); nrng = np.random.default_rng(SEED)
TRI = np.array(list(itertools.combinations(range(N), 3)))

def float_chi(G):
    G = G / np.linalg.norm(G, axis=1)[:, None]
    d = np.einsum('ij,ij->i', G[TRI[:, 0]], np.cross(G[TRI[:, 1]], G[TRI[:, 2]]))
    if np.min(np.abs(d)) < 1e-9: return None
    return O.chi_from_vec(np.where(d > 0, 1, -1), N)

_fc = {}
def evaluate(C):
    key = C.tobytes()
    if key in _fc: return _fc[key]
    S = O.State(C); out = {}
    if OBJ == 'game':
        g = O.game(S, bt, wt); u = O.U0(S, bt, wt); out = dict(game=g, U0=u, score=g + 0.15 * u)
    elif OBJ == 'X':
        L = E.laws(S, bt, wt); xs = [v for v in (L['X_row'], L['X_col']) if v is not None]
        m = min(xs) if xs else 99
        out = dict(X=m, X_row=L['X_row'], X_col=L['X_col'], n3iso=L['n3iso'], nI=L['nI'], score=-m + 0.3 * L['n3iso'] if xs else -99)
    elif OBJ == 'oddgap':
        import item2_lib as P
        r = P.peel_quick(S, C)
        out = dict(r, score=2 * (r['gap1'] % 2) + (1 if r['oddopt'] else 0) - 0.05 * r['gap1'])
    if len(_fc) > 20000: _fc.clear()
    _fc[key] = out
    return out

def load_seeds():
    out = []
    for f in SEEDF.split(','):
        d = json.load(open(f)); lists = []
        if isinstance(d, dict) and isinstance(d.get('g'), list): lists.append([d])
        for kk in ('best', 'top', 'fails', 'cases', 'reservoir', 'kills'):
            if isinstance(d, dict) and isinstance(d.get(kk), list): lists.append(d[kk])
        for lst in lists:
            for x in lst:
                if not isinstance(x, dict) or not x.get('g'): continue
                if 'game' in x and float(x['game']) < MINSG: continue
                g = np.array([[float(O.exact(v)) for v in p] for p in x['g']])
                if len(g) in (N, N - 2): out.append(g)
    return out

def extend(g):
    if len(g) == N: return g.copy()
    p = rng.choice(['end', 'front', 'mid'])
    i = len(g) if p == 'end' else (0 if p == 'front' else rng.randrange(1, len(g)))
    a = g[max(i - 1, 0)]; b = g[min(i, len(g) - 1)]
    new = []
    for _ in range(2):
        v = (a + b) / 2 + rng.choice([0.03, 0.1, 0.3]) * nrng.normal(size=3); new.append(v)
    return np.vstack([g[:i], np.array(new), g[i:]])

def move(g):
    h = g.copy(); r = rng.random()
    if r < 0.6:
        i = rng.randrange(N); h[i] = h[i] / np.linalg.norm(h[i]) + rng.choice([0.003, 0.01, 0.03, 0.1, 0.3]) * nrng.normal(size=3)
    elif r < 0.75:
        h = h / np.linalg.norm(h, axis=1)[:, None] + 0.01 * nrng.normal(size=h.shape)
    elif r < 0.85:
        i = rng.randrange(N); h[i] = -h[i]
    elif r < 0.95:     # push vector i towards the plane of j, l (flips few signs)
        i, j, l = rng.sample(range(N), 3); n = np.cross(h[j], h[l]); n /= np.linalg.norm(n)
        hi = h[i] / np.linalg.norm(h[i]); h[i] = hi - (1 + 0.05 * rng.random()) * np.dot(hi, n) * n
    else:
        i = rng.randrange(N - 1); h[[i, i + 1]] = h[[i + 1, i]]
    return h

seeds = load_seeds(); log('seeds loaded: %d (N or N-2 = %d / %d vectors)' % (len(seeds), N, N - 2))
t0 = time.time(); LASTCK = [time.time()]; steps = 0; best = None; hits = []; hist = collections.Counter(); starts = 0; pool = []
while time.time() - t0 < SECS:
    g = extend(seeds[rng.randrange(len(seeds))]) if (not pool or rng.random() < 0.5) else pool[rng.randrange(len(pool))][1].copy()
    C = float_chi(g)
    if C is None: continue
    cur = evaluate(C); starts += 1; T = 0.4
    for it in range(500):
        if time.time() - t0 > SECS: break
        h = move(g); C2 = float_chi(h)
        if C2 is None: continue
        v = evaluate(C2); steps += 1
        if OBJ == 'game': hist[v['game']] += 1
        elif OBJ == 'X': hist[v['X']] += 1
        else: hist[(v['gap1'], v['oddopt'])] += 1
        d = v['score'] - cur['score']
        if d >= 0 or rng.random() < math.exp(d / T):
            g, cur = h, v
            if best is None or v['score'] > best[0]: best = (v['score'], h.copy(), v)
            if len(pool) < 40 or v['score'] > min(p[0] for p in pool):
                pool.append((v['score'], h.copy())); pool.sort(key=lambda z: -z[0]); pool = pool[:40]
        hit = (OBJ == 'game' and v['game'] > BESTHIT[0]) or (OBJ == 'X' and v['X'] < 0) or (OBJ == 'oddgap' and v['gap1'] % 2 == 1)
        if hit:
            Cx = O.chi_from_coords(h.tolist())
            if Cx is not None:
                _fc.pop(Cx.tobytes(), None); vx = evaluate(Cx)
                ok = (OBJ == 'game' and vx['game'] > BESTHIT[0]) or (OBJ == 'X' and vx['X'] < 0) or (OBJ == 'oddgap' and vx['gap1'] % 2 == 1)
                if ok:
                    hits.append(dict(g=h.tolist(), v={k: (str(x) if not isinstance(x, (int, float)) else x) for k, x in vx.items()}))
                    log('HIT (exact signs)', vx, 'elapsed %.0f s' % (time.time() - t0)); BESTHIT[0] = vx['game']
                    with open(OUTJ + '.hits.jsonl', 'a') as HF: HF.write(json.dumps(dict(elapsed=round(time.time() - t0, 1), g=h.tolist(), v=hits[-1]['v'])) + '\n')
        T = max(0.05, T * 0.995)
    if time.time() - LASTCK[0] > 300:
        LASTCK[0] = time.time()
        json.dump(dict(argv=sys.argv, checkpoint=True, elapsed=time.time() - t0, steps=steps, nhits=len(hits), best=(best[1].tolist() if best else None),
                       best_v=(str(best[2]) if best else None), hist={str(k): v for k, v in hist.items()}, pool=[p[1].tolist() for p in pool[:20]]), open(OUTJ, 'w'))
log('steps %d, starts %d, elapsed %.0f s, best score %s, best %s' % (steps, starts, time.time() - t0, best[0] if best else None, best[2] if best else None))
log('histogram: %s' % dict(sorted(hist.items(), key=lambda z: str(z[0]))))
json.dump(dict(argv=sys.argv, steps=steps, hits=hits, best=(best[1].tolist() if best else None), best_v=(str(best[2]) if best else None),
               hist={str(k): v for k, v in hist.items()}, pool=[p[1].tolist() for p in pool[:20]]), open(OUTJ, 'w'))
