"""P393: as P392 (walk392.py) but the exact game on EVERY step (no upper-bound shortcut) and seeds filtered to
stored states with an exact game (mode != ub) and game >= 0. Also counts distinct sign vectors at game = 0 and at U0 > 0.
Original P392 docstring: climb one size at a time. Seeds = stored states of size N - 2 (P391b 'top' lists or P392 'best' lists), deduplicated by
sign vector; each start inserts 2 path points; the walk stores its 40 best-scoring distinct states.
usage: python3 walk392.py N SECS SEED OUT.json SEEDFILE[,SEEDFILE..] [NTOP]"""
import sys, os, json, time, math, random, collections
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'p378')); sys.path.insert(0, os.path.join(HERE, '..', 'p385'))
import walk378 as W, greedy379 as Gr, face385 as F
I = W.I
CAP = 10**9  # P393: exact game on every step
def evaluate(vec, N, tix):
    fc = F.Face(vec, N, tix); n3 = sum(1 for f in fc.blocks if fc.A[f]['c'] == 3)
    nt = len(fc.taus); mode = 'exact'
    if nt <= CAP:
        game = int(I.game_dp(fc.A, fc.k, W.BT, W.WT))
    else:
        gm = Gr.Game(fc.A, fc.k); lab = gm.lsp(gm.mu_opt({l: 0 for l in gm.taus})); ub = gm.total(lab)
        if ub > 0: game = int(I.game_dp(fc.A, fc.k, W.BT, W.WT)); mode = 'exact_big'
        else: game = int(ub); mode = 'ub'
    return dict(k=fc.k, U0=int(fc.U0), game=game, mode=mode, ntaus=nt, n3=n3)
def exact_signs(g, tix):
    G = [[Fr(float(x)) for x in p] for p in g]; out = np.zeros(len(tix), dtype=np.int8)
    for (a, b, c), i in tix.items():
        A, B, C = G[a], G[b], G[c]
        d = A[0] * (B[1] * C[2] - B[2] * C[1]) - A[1] * (B[0] * C[2] - B[2] * C[0]) + A[2] * (B[0] * C[1] - B[1] * C[0])
        if d == 0: return None
        out[i] = 1 if d > 0 else -1
    return out
if __name__ == '__main__':
    N, secs, seed, outj = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    seedfiles = [s for s in sys.argv[5].split(',') if s] if len(sys.argv) > 5 else []
    tix = W.tix_of(N); rng = random.Random(seed); nrng = np.random.default_rng(seed); T0 = 0.3; MAXV = 400
    NTOP = int(sys.argv[6]) if len(sys.argv) > 6 else 10**9
    pool = []
    for sf in seedfiles:
        d = json.load(open(sf))
        for x in d.get('best', d.get('top', [])):
            if x.get('g') and len(x['g']) == N - 2 and x.get('mode') != 'ub' and x['game'] >= 0: pool.append((x['game'] + 0.1 * x['U0'], x['g']))
    pool.sort(key=lambda z: -z[0]); seeds = []; seen = set(); tixs = W.tix_of(N - 2)
    for sc0, gg in pool:
        v = W.chi_vec_from_coords(np.array(gg, dtype=float), tixs)
        if v is None or v.tobytes() in seen: continue
        seen.add(v.tobytes()); seeds.append(np.array(gg, dtype=float))
        if len(seeds) >= NTOP: break
    best = {}
    ext_hist = collections.Counter(); ext_U0 = collections.Counter()
    def unit(x): return x / np.linalg.norm(x)
    def start():
        g = [unit(p) for p in seeds[rng.randrange(len(seeds))]]
        r = rng.random(); where = 'end' if r < 0.5 else ('front' if r < 0.75 else 'mid')
        sig = 0.05 if rng.random() < 0.5 else 0.3
        while len(g) < N:
            if where == 'end': i = len(g)
            elif where == 'front': i = 0
            else: i = rng.randrange(1, len(g))
            a = g[i - 1] if i > 0 else g[0]; b = g[i] if i < len(g) else g[-1]
            g.insert(i, unit(unit(a + b) + sig * nrng.normal(size=3)))
        return np.array(g), where + ('_s' if sig < 0.1 else '_L')
    hist_game = collections.Counter(); hist_U0 = collections.Counter(); modes = collections.Counter(); srcs = collections.Counter()
    z0 = set(); zU = set()
    kills = []; top = []; steps = acc = 0; t_end = time.time() + secs; maxU0 = None; maxgame = None
    while time.time() < t_end:
        g, sname = start(); vec = W.chi_vec_from_coords(g, tix)
        if vec is None: continue
        e = evaluate(vec, N, tix); sc = e['game'] + 0.1 * e['U0']; nv = 0; srcs[sname] += 1
        ext_hist[e['game']] += 1; ext_U0[e['U0']] += 1
        while nv < MAXV and time.time() < t_end:
            g2 = g.copy(); r = rng.random()
            if r < 0.85:
                i = rng.randrange(N); g2[i] = g2[i] + rng.choice((0.02, 0.1, 0.4)) * nrng.normal(size=3)
            elif r < 0.95:
                i = rng.randrange(N); g2[i] = -g2[i]
            else:
                u, v = rng.sample(range(N), 2); g2[[u, v]] = g2[[v, u]]
            vec2 = W.chi_vec_from_coords(g2, tix)
            if vec2 is None: continue
            nv += 1; steps += 1
            e2 = evaluate(vec2, N, tix); sc2 = e2['game'] + 0.1 * e2['U0']; modes[e2['mode']] += 1
            hist_game[e2['game']] += 1; hist_U0[e2['U0']] += 1
            if e2['game'] == 0: z0.add(vec2.tobytes())
            if e2['U0'] > 0: zU.add(vec2.tobytes())
            maxU0 = e2['U0'] if maxU0 is None else max(maxU0, e2['U0']); maxgame = e2['game'] if maxgame is None else max(maxgame, e2['game'])
            if e2['game'] > 0 and e2['mode'] != 'ub' and len(kills) < 50:
                ex = exact_signs(g2, tix)
                ok = ex is not None and bool((ex == vec2).all())
                e3 = evaluate(ex, N, tix) if ok else None
                kills.append(dict(e2, g=g2.tolist(), exact_signs_agree=ok, game_exact_signs=(e3['game'] if e3 else None)))
            if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / T0):
                g, vec, e, sc = g2, vec2, e2, sc2; acc += 1
                kb = vec.tobytes()
                if kb not in best and (len(best) < 40 or sc > min(b[0] for b in best.values())):
                    best[kb] = (sc, dict(e, g=g.tolist()))
                    if len(best) > 40: del best[min(best, key=lambda z: best[z][0])]
                if e['U0'] > 0:
                    top.append((sc, dict(e, g=g.tolist()))); top = sorted(top, key=lambda z: -z[0])[:30]
    res = dict(argv=sys.argv, N=N, seed=seed, secs=secs, steps=steps, accepted=acc, starts=dict(srcs), modes=dict(modes),
               hist_game={str(k): v for k, v in sorted(hist_game.items())}, hist_U0={str(k): v for k, v in sorted(hist_U0.items())},
               maxU0=maxU0, maxgame=maxgame, nseeds=len(seeds), ext_game={str(k): v for k, v in sorted(ext_hist.items())}, ext_U0={str(k): v for k, v in sorted(ext_U0.items())}, nkills=len(kills), kills=kills, distinct_game0=len(z0), distinct_U0pos=len(zU), top=[t[1] for t in top], best=[b[1] for b in sorted(best.values(), key=lambda z: -z[0])])
    json.dump(res, open(outj, 'w'))
    print('distinct sign vectors: game=0 %d, U0>0 %d' % (len(z0), len(zU)))
    print('N=%d seed=%d steps=%d acc=%d maxU0=%s maxgame=%s kills=%d U0>0 evaluated: %d game=0 evaluated: %d modes %s starts %s seeds %d; extensions: game %s U0>0 %d' % (
        N, seed, steps, acc, maxU0, maxgame, len(kills), sum(v for k, v in hist_U0.items() if k > 0), hist_game.get(0, 0), dict(modes), dict(srcs), len(seeds), dict(sorted(ext_hist.items())[-4:]), sum(v for k, v in ext_U0.items() if k > 0)))
