"""P384 walk: annealing on abstract chirotopes (GP-checked flips, transpositions, reorientations) or real paths (vector moves), score =
exact route cost (exhaustive family search, cap 5000 families) + 0.25 * U0.  Kill: route > 0 (recorded with an uncapped exhaustive
recheck and the exact game value).  Every accepted move is evaluated (no test is skipped on rejected moves: the kill test runs on every
evaluated state).
usage: python3 walk384.py MODE(abs|real) OUT.json SECONDS SEED STARTS.json N [T0]"""
import sys, os, json, time, math, random, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route384 as R
W = R.W; I = R.I
mode, out, secs, seed, startf, N = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4]), sys.argv[5], int(sys.argv[6])
T0 = float(sys.argv[7]) if len(sys.argv) > 7 else 0.4
real = (mode == 'real')
tix = W.tix_of(N); trip = list(tix)
INC = [np.array([i for t, i in tix.items() if e in t]) for e in range(N)]
rng = random.Random(seed); nrng = np.random.default_rng(seed)
starts = []
for r in json.load(open(startf))['kept']:
    if r['N'] != N: continue
    if real and r['g'] is None: continue
    starts.append((np.array(r['g'], dtype=float) if real else None, np.array(r['chi'], dtype=np.int8)))
for t in range(1, N + 1, 2):
    g = W.tailpath(N, t); v = W.chi_vec_from_coords(g, tix)
    if v is not None: starts.append((g, v))
def ev(vec):
    e, g = R.route_eval(vec, N, tix, exhaustive=True, cap=5000)
    return e, e['route'] + 0.25 * e['U0']
hist = collections.Counter(); kills = []; steps = acc = tried = 0; best = None; tend = time.time() + secs; nU0pos = 0
while time.time() < tend:
    g, vec = starts[rng.randrange(len(starts))]
    g = None if g is None else g.copy(); vec = vec.copy()
    e, sc = ev(vec); nv = 0
    while nv < 300 and time.time() < tend:
        tried += 1
        if real:
            g2 = g.copy(); r = rng.random()
            if r < 0.85:
                i = rng.randrange(N); g2[i] = g2[i] + rng.choice((0.02, 0.1, 0.4)) * nrng.normal(size=3)
            elif r < 0.95:
                i = rng.randrange(N); g2[i] = -g2[i]
            else:
                u, v_ = rng.sample(range(N), 2); g2[[u, v_]] = g2[[v_, u]]
            vec2 = W.chi_vec_from_coords(g2, tix)
            if vec2 is None: continue
        else:
            vec2 = vec.copy(); r = rng.random()
            if r < 0.75:
                t = trip[rng.randrange(len(trip))]; i = tix[t]; vec2[i] = -vec2[i]
                if not W.gp_ok_triple(vec2, N, t, tix): continue
            elif r < 0.9:
                u, v_ = sorted(rng.sample(range(N), 2)); s_, sg = W.perm_maps(N, u, v_, tix); vec2 = vec[s_] * sg
            else:
                ee = rng.randrange(N); vec2[INC[ee]] = -vec2[INC[ee]]
        nv += 1; steps += 1
        e2, sc2 = ev(vec2)
        nU0pos += e2['U0'] > 0
        hist[(e2['U0'], e2['route'])] += 1
        if best is None or (e2['route'], e2['U0']) > best: best = (e2['route'], e2['U0'])
        if e2['route'] > 0 and len(kills) < 50:
            ex, gg = R.route_eval(vec2, N, tix, exhaustive=True, cap=10 ** 7)
            chi = W.FastChi(N, vec2, tix); G = I.build(chi); G['chi'] = chi; A = I.abstract(G)
            game = int(I.game_dp(A, G['k'], W.BT, W.WT))
            kills.append(dict(route_capped=e2['route'], route_exhaustive=ex['route'], capped=ex['capped'], U0=e2['U0'], game=game,
                              ncand=ex['ncand'], vec=vec2.tolist(), g=(g2.tolist() if real else None),
                              gp_all=(None if real else bool(W.gp_ok_all(vec2, N, tix)))))
        if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / T0):
            vec, e, sc = vec2, e2, sc2; acc += 1
            if real: g = g2
res = dict(argv=sys.argv, mode=mode, N=N, seed=seed, steps=steps, accepted=acc, tried=tried, best_route_U0=best, nU0pos=nU0pos,
           nkills=len(kills), kills=kills, hist={'%d,%d' % k: v for k, v in sorted(hist.items())})
json.dump(res, open(out, 'w'))
print('%s N=%d seed=%d steps=%d evaluated U0>0 %d best (route, U0)=%s kills=%d' % (mode, N, seed, steps, nU0pos, best, len(kills)))
