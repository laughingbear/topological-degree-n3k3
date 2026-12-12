"""P378: falsification walks on the grid game (referee batch-10 library: rlib10 + item3_game_vs_lp, exact row DP game, own LP).
usage: python3 walk378.py MODE OUT.json SECONDS SEED START_SPEC N [T0] [--every n]
  MODE: absA (abstract chirotope walk, maximise game), absB (abstract, maximise game - (LP - k^2)),
        realA / realB (coordinate walk on real paths, same objectives)
Every output json records argv."""
import sys, os, json, time, math, random, itertools, collections
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'code'))
import rlib10 as L
import item3_game_vs_lp as I
BT, WT = I.load_tables(os.path.join(HERE, 'reflogs'))

def perm_sign(a, b, c):
    s = 1
    if a > b: s = -s
    if a > c: s = -s
    if b > c: s = -s
    return s

class FastChi(L.Chi):
    """Chi on a numpy sign vector (sorted triples in combinations order)"""
    def __init__(self, N, vec, tix):
        self.N = N; self.vec = vec; self.tix = tix
        self.t = {tr: int(vec[i]) for tr, i in tix.items()}

def tix_of(N):
    return {t: i for i, t in enumerate(itertools.combinations(range(N), 3))}

def chi_vec_from_coords(g, tix, tol=1e-9):
    G = np.asarray(g, dtype=float); G = G / np.linalg.norm(G, axis=1)[:, None]
    T = np.array(list(tix))
    d = np.einsum('ij,ij->i', G[T[:, 0]], np.cross(G[T[:, 1]], G[T[:, 2]]))
    if np.min(np.abs(d)) < tol:
        return None
    return np.where(d > 0, 1, -1).astype(np.int8)

def gp_ok_triple(chi, N, t, tix):
    def c(a, b, d):
        return perm_sign(a, b, d) * int(chi[tix[tuple(sorted((a, b, d)))]])
    for s in t:
        x, y = [u for u in t if u != s]
        rest = [u for u in range(N) if u not in t]
        for p, q in itertools.combinations(rest, 2):
            a, b, cc, d = sorted((x, y, p, q))
            t1 = c(s, a, b) * c(s, cc, d); t2 = -c(s, a, cc) * c(s, b, d); t3 = c(s, a, d) * c(s, b, cc)
            if t1 == t2 == t3:
                return False
    return True

def gp_ok_all(chi, N, tix):
    def c(a, b, d):
        return perm_sign(a, b, d) * int(chi[tix[tuple(sorted((a, b, d)))]])
    for s in range(N):
        rest = [u for u in range(N) if u != s]
        for a, b, cc, d in itertools.combinations(rest, 4):
            t1 = c(s, a, b) * c(s, cc, d); t2 = -c(s, a, cc) * c(s, b, d); t3 = c(s, a, d) * c(s, b, cc)
            if t1 == t2 == t3:
                return False
    return True

def evaluate(vec, N, tix, need_lp=False):
    chi = FastChi(N, vec, tix)
    G = I.build(chi); G['chi'] = chi; k = G['k']
    A = I.abstract(G)
    gv = I.game_dp(A, k, BT, WT)
    ihex = ibx = iby = ibxy = 0; nB = collections.Counter()
    hexpos = []; bpos = []
    for f, fa in A.items():
        if fa['kind'] != 'B':
            continue
        nB[fa['c']] += 1
        if fa['c'] != 3:
            continue
        if not fa['ports']:
            ihex += 1; hexpos.append(fa['st'])
        elif all(Q is None for Q in fa['ports'].values()):
            s, t = fa['st']; ps = set(fa['ports'])
            if s == 1 and ps == {'Xup'}: ibx += 1
            elif t == k and ps == {'Ylo'}: iby += 1
            elif s == 1 and t == k and ps == {'Xup', 'Ylo'}: ibxy += 1
            else: raise ValueError('unexpected boundary B3 %s %s' % (fa['st'], ps))
            bpos.append((fa['st'], sorted(ps)))
    out = dict(k=k, game=gv, Ihex=ihex, IbX=ibx, IbY=iby, IbXY=ibxy, nB=dict(nB), hexpos=hexpos, bpos=bpos)
    if need_lp:
        out['LP'] = I.parity_lp(G) if any(G['cyc'][f] for f in G['faces']) else 0.0
        out['gap'] = float(gv) - (out['LP'] - k * k)
    return out


# ------------------------------------------------------------------ walk driver
def tailpath(N, t):
    """P364's odd-tail realisation (copied from p372/walk372.py)"""
    order = list(range(N - t)) + list(range(N - 1, N - t - 1, -1)); pos = {l: p for p, l in enumerate(order)}
    th = 2 * np.pi * np.arange(N) / N
    return np.array([(-1) ** l * np.array([np.cos(th[pos[l]]), np.sin(th[pos[l]]), 1.0]) for l in range(N)])

def load_starts(spec, N):
    out = []
    for fn in spec.split(','):
        if fn == 'tails':
            out += [('g', tailpath(N, t).tolist(), 'tail%d' % t) for t in range(1, N + 1, 2)]
            continue
        D = json.load(open(fn))
        if isinstance(D, dict) and 'kept' in D:
            if D['N'] == N:
                out += [('chi', r['chi'], os.path.basename(fn)) for r in D['kept']]
            continue
        if isinstance(D, dict):
            D = D.get('states', [])
        out += [('g', r['g'], os.path.basename(fn)) for r in D if len(r['g']) == N]
    return out

_PERM = {}
def perm_maps(N, u, v, tix):
    if (u, v) not in _PERM:
        p = list(range(N)); p[u], p[v] = v, u
        src = np.empty(len(tix), dtype=np.int64); sg = np.empty(len(tix), dtype=np.int8)
        for (a, b, c), i in tix.items():
            pa, pb, pc = p[a], p[b], p[c]
            src[i] = tix[tuple(sorted((pa, pb, pc)))]; sg[i] = perm_sign(pa, pb, pc)
        _PERM[(u, v)] = (src, sg)
    return _PERM[(u, v)]

def main(argv):
    mode, out, secs, seed, spec, N = argv[0], argv[1], float(argv[2]), int(argv[3]), argv[4], int(argv[5])
    T0 = float(argv[6]) if len(argv) > 6 and not argv[6].startswith('--') else 0.3
    MAXV = 400
    obj = mode[-1]; real = mode.startswith('real'); need_lp = (obj == 'B')
    tix = tix_of(N); trip = list(tix); k = (N - 2) // 2; K2 = k * k
    INC = [np.array([i for t, i in tix.items() if e in t]) for e in range(N)]
    rng = random.Random(seed); nrng = np.random.default_rng(seed)
    starts = load_starts(spec, N)
    if real:
        starts = [s for s in starts if s[0] == 'g']
    def score(e):
        I_ = e['Ihex'] + e['IbX'] + e['IbY'] + e['IbXY']
        base = float(e['game']) if obj == 'A' else e['gap']
        return base + 0.05 * min(I_, 20)
    hist_game = collections.Counter(); hist_gap = collections.Counter(); hist_I = collections.Counter()
    kills = []; bigap = []; reservoir = []; nres = 0; steps = acc = tried = restarts = 0
    best = dict(game=None, gap=None)
    t_end = time.time() + secs
    while time.time() < t_end:
        kind, data, srcname = starts[rng.randrange(len(starts))]
        restarts += 1
        if kind == 'g':
            g = np.array(data, dtype=float); vec = chi_vec_from_coords(g, tix)
            if vec is None:
                continue
        else:
            g = None; vec = np.array(data, dtype=np.int8)
        e = evaluate(vec, N, tix, need_lp); sc = score(e); nv = 0
        while nv < MAXV and time.time() < t_end:
            tried += 1
            if real:
                g2 = g.copy(); r = rng.random()
                if r < 0.85:
                    i = rng.randrange(N); g2[i] = g2[i] + rng.choice((0.02, 0.1, 0.4)) * nrng.normal(size=3)
                elif r < 0.95:
                    i = rng.randrange(N); g2[i] = -g2[i]
                else:
                    u, v = rng.sample(range(N), 2); g2[[u, v]] = g2[[v, u]]
                vec2 = chi_vec_from_coords(g2, tix)
                if vec2 is None:
                    continue
            else:
                vec2 = vec.copy(); r = rng.random()
                if r < 0.75:
                    t = trip[rng.randrange(len(trip))]; i = tix[t]; vec2[i] = -vec2[i]
                    if not gp_ok_triple(vec2, N, t, tix):
                        continue
                elif r < 0.9:
                    u, v = sorted(rng.sample(range(N), 2)); src, sg = perm_maps(N, u, v, tix); vec2 = vec[src] * sg
                else:
                    ee = rng.randrange(N); vec2[INC[ee]] = -vec2[INC[ee]]
            nv += 1; steps += 1
            e2 = evaluate(vec2, N, tix, need_lp); sc2 = score(e2)
            if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / T0):
                vec, e, sc = vec2, e2, sc2; acc += 1
                if real:
                    g = g2
                gv = e['game']; hist_game[str(gv)] += 1
                I_ = e['Ihex'] + e['IbX'] + e['IbY'] + e['IbXY']; hist_I[I_] += 1
                if best['game'] is None or gv > Fr(best['game']):
                    best['game'] = str(gv)
                rec = dict(e, game=str(gv), vec=vec.tolist(), g=(g.tolist() if real else None), src=srcname)
                if need_lp:
                    hist_gap[round(e['gap'], 4)] += 1
                    if best['gap'] is None or e['gap'] > best['gap']:
                        best['gap'] = e['gap']
                    if e['gap'] >= 2 - 1e-6 and len(bigap) < 200:
                        bigap.append(rec)
                if gv > 0 and len(kills) < 200:
                    if 'LP' not in rec:
                        rec['LP'] = I.parity_lp(dict(I.build(FastChi(N, vec, tix)), chi=FastChi(N, vec, tix)))
                    if not real:
                        rec['gp_all'] = gp_ok_all(vec, N, tix)
                    kills.append(rec)
                nres += 1                                  # reservoir sample of accepted states (census input)
                if len(reservoir) < 1500:
                    reservoir.append(rec)
                elif rng.random() < 1500 / nres:
                    reservoir[rng.randrange(1500)] = rec
    res = dict(argv=['walk378.py'] + list(argv), N=N, k=k, mode=mode, seed=seed, secs=secs, T0=T0, steps=steps, tried=tried,
               accepted=acc, restarts=restarts, nstarts=len(starts), best=best,
               hist_game=dict(sorted(hist_game.items(), key=lambda x: Fr(x[0]))), hist_gap={str(a): b for a, b in sorted(hist_gap.items())},
               hist_I=dict(sorted(hist_I.items())), nkills=len(kills), kills=kills, nbigap=len(bigap), bigap=bigap, reservoir=reservoir)
    json.dump(res, open(out, 'w'))
    print('%s N=%d seed=%d steps=%d acc=%d best=%s kills=%d gap>=2: %d' % (mode, N, seed, steps, acc, best, len(kills), len(bigap)))

if __name__ == '__main__':
    main(sys.argv[1:])
