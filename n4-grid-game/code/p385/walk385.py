"""P385 walk: annealing on abstract chirotopes (GP-checked flips, transpositions, reorientations) or real paths (vector moves), as in
P384, score = game_4 + 0.25 * U0 (game_4: face-disjoint connected structures of <= 4 shared facets).  On EVERY evaluated state the exact
game is also computed (full structure enumeration if <= 14 facets, else game_dp), so kill (b) game > 0 is tested on every evaluated state.
Kill (a): game_4 > 0 (record game_m for m = 1..8, the exact game, the best family).
usage: python3 walk385.py MODE(abs|real) OUT.json SECONDS SEED STARTS.json N [T0]"""
import sys, os, json, time, math, random, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import face385 as F
W = F.W; I = F.I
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
    fc = F.Face(vec, N, tix)
    if fc.U0 <= 0:
        e = dict(U0=fc.U0, g4=fc.U0, game=None)
        return e, fc.U0 * 1.25, fc
    full = len(fc.taus) <= 14
    st = fc.structures(len(fc.taus) if full else 4)
    g4 = fc.U0 + fc.pack([s for s in st if len(s[0]) <= 4])[0]
    game = (fc.U0 + fc.pack(st)[0]) if full else int(I.game_dp(fc.A, fc.k, W.BT, W.WT))
    e = dict(U0=fc.U0, g4=g4, game=game, ntaus=len(fc.taus))
    return e, g4 + 0.25 * fc.U0, fc
hist = collections.Counter(); kills = []; steps = acc = tried = 0; best = None; tend = time.time() + secs; nU0pos = 0; gamepos = []
kseen = set()
while time.time() < tend:
    g, vec = starts[rng.randrange(len(starts))]
    g = None if g is None else g.copy(); vec = vec.copy()
    e, sc, _ = ev(vec); nv = 0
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
        e2, sc2, fc2 = ev(vec2)
        nU0pos += e2['U0'] > 0
        hist[(e2['U0'], e2['g4'])] += 1
        if e2['game'] is not None and e2['game'] > 0 and len(gamepos) < 50:
            gamepos.append(dict(U0=e2['U0'], game=e2['game'], game_dp=int(I.game_dp(fc2.A, fc2.k, W.BT, W.WT)), vec=vec2.tolist(),
                                g=(g2.tolist() if real else None)))
        if best is None or (e2['g4'], e2['U0']) > best: best = (e2['g4'], e2['U0'])
        key = tuple(vec2.tolist())
        if e2['g4'] > 0 and key not in kseen and len(kills) < 50:
            kseen.add(key)
            st = fc2.structures(min(len(fc2.taus), 8) if len(fc2.taus) <= 14 else 6)
            gm = {m: fc2.U0 + fc2.pack([s for s in st if len(s[0]) <= m])[0] for m in range(1, 9)}
            v, sel = fc2.pack(st)
            jn = []
            for s in sel:
                cnt = collections.Counter(n for i in s[0] for n in fc2.ends[fc2.taus[i]])
                jn += [[('B%d' % fc2.A[n[1]]['c']) if n[0] == 'B' else 'R', c] for n, c in cnt.items() if c >= 3]
            kills.append(dict(U0=e2['U0'], g4=e2['g4'], game=e2['game'], game_dp=int(I.game_dp(fc2.A, fc2.k, W.BT, W.WT)), game_m=gm,
                              best=sorted((len(s[0]), s[1]) for s in sel), junctions=jn, ntaus=len(fc2.taus), k=fc2.k,
                              vec=vec2.tolist(), g=(g2.tolist() if real else None),
                              gp_all=(None if real else bool(W.gp_ok_all(vec2, N, tix)))))
        if sc2 >= sc or rng.random() < math.exp((sc2 - sc) / T0):
            vec, e, sc = vec2, e2, sc2; acc += 1
            if real: g = g2
res = dict(argv=sys.argv, mode=mode, N=N, seed=seed, steps=steps, accepted=acc, tried=tried, best_g4_U0=best, nU0pos=nU0pos,
           ngamepos=len(gamepos), gamepos=gamepos, nkills=len(kills), kills=kills, hist={'%d,%d' % k: v for k, v in sorted(hist.items())})
json.dump(res, open(out, 'w'))
print('%s N=%d seed=%d steps=%d evaluated U0>0 %d best (g4, U0)=%s kills(g4>0)=%d game>0=%d' % (mode, N, seed, steps, nU0pos, best, len(kills), len(gamepos)))
