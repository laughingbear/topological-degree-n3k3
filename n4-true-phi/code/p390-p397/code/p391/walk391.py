"""P391: adversarial search for real paths with game > 0 at k = 8-10.
usage: python3 walk391.py N SECS SEED OUT.json SEEDFILE[,SEEDFILE..]"""
import sys, os, json, time, math, random, collections
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'p378')); sys.path.insert(0, os.path.join(HERE, '..', 'p385'))
import walk378 as W, greedy379 as Gr, face385 as F
I = W.I
CAP = 24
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
    seeds = []
    for sf in seedfiles:
        for x in json.load(open(sf))['fails']:
            if x.get('g') and len(x['g']) == N: seeds.append(np.array(x['g'], dtype=float))
    def start():
        r = rng.random()
        if seeds and r < 1 / 3: return seeds[rng.randrange(len(seeds))].copy(), 'seed'
        if r < 2 / 3:
            g = [nrng.normal(size=3)]; g[0] /= np.linalg.norm(g[0])
            for _ in range(N - 1):
                x = g[-1] + 0.35 * nrng.normal(size=3); g.append(x / np.linalg.norm(x))
            return np.array(g), 'smooth'
        return nrng.normal(size=(N, 3)), 'gauss'
    hist_game = collections.Counter(); hist_U0 = collections.Counter(); modes = collections.Counter(); srcs = collections.Counter()
    kills = []; top = []; steps = acc = 0; t_end = time.time() + secs; maxU0 = None; maxgame = None
    while time.time() < t_end:
        g, sname = start(); vec = W.chi_vec_from_coords(g, tix)
        if vec is None: continue
        e = evaluate(vec, N, tix); sc = e['game'] + 0.1 * e['U0']; nv = 0; srcs[sname] += 1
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
            maxU0 = e2['U0'] if maxU0 is None else max(maxU0, e2['U0']); maxgame = e2['game'] if maxgame is None else max(maxgame, e2['game'])
            if e2['game'] > 0 and e2['mode'] != 'ub' and len(kills) < 50:
                ex = exact_signs(g2, tix)
                ok = ex is not None and bool((ex == vec2).all())
                e3 = evaluate(ex, N, tix) if ok else None
                kills.append(dict(e2, g=g2.tolist(), exact_signs_agree=ok, game_exact_signs=(e3['game'] if e3 else None)))
            if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / T0):
                g, vec, e, sc = g2, vec2, e2, sc2; acc += 1
                if e['U0'] > 0:
                    top.append((sc, dict(e, g=g.tolist()))); top = sorted(top, key=lambda z: -z[0])[:30]
    res = dict(argv=sys.argv, N=N, seed=seed, secs=secs, steps=steps, accepted=acc, starts=dict(srcs), modes=dict(modes),
               hist_game={str(k): v for k, v in sorted(hist_game.items())}, hist_U0={str(k): v for k, v in sorted(hist_U0.items())},
               maxU0=maxU0, maxgame=maxgame, nkills=len(kills), kills=kills, top=[t[1] for t in top])
    json.dump(res, open(outj, 'w'))
    print('N=%d seed=%d steps=%d acc=%d maxU0=%s maxgame=%s kills=%d U0>0 evaluated: %d modes %s starts %s' % (
        N, seed, steps, acc, maxU0, maxgame, len(kills), sum(v for k, v in hist_U0.items() if k > 0), dict(modes), dict(srcs)))
