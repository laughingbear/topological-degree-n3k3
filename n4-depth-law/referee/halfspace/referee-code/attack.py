# Referee's counterexample search for the conjectures in "Not claimed":
#   pair  : max over pairs |w_x + w_y - w_xy|  > 2b-1 ?
#   triple: max over triples |S({x,y,z})|      > 3b-3 ?
#   H     : |deg| > f_b(h) for some hyperplane through three vectors with h points on its smaller open side ?
# Random restarts + plateau hill-climbing (single-vertex moves at several scales).  Float evaluation; any hit is
# re-verified in exact integer arithmetic (td.py) after rounding the map to integers.
#   python3 attack.py <target> <V> <seconds> <seed> <maps.json or ->
import sys, json, time, itertools, math
import numpy as np
sys.path.insert(0, '/home/claude/ref')
target, V, T, seed = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
stored = sys.argv[5] if len(sys.argv) > 5 else '-'
rng = np.random.default_rng(seed); b = (V - 3) // 2
F = np.array([(i, (i + 1) % V, j, (j + 1) % V) for i in range(V) for j in range(i + 1, V)
              if not ({i, (i + 1) % V} & {j, (j + 1) % V})])
NF = len(F)
masks = [m for m in range(1, 15)]                                  # nonempty proper subsets of the 4 positions
sub = {1: [], 2: [], 3: []}
for m in masks:
    pos = [k for k in range(4) if m >> k & 1]; sub[len(pos)].append((m, pos))
def flat(idx):                                                      # sorted vertex tuple -> flat index
    idx = np.sort(idx, axis=1); out = idx[:, 0]
    for k in range(1, idx.shape[1]): out = out * V + idx[:, k]
    return out
tabs = {r: [(m, flat(F[:, pos])) for m, pos in sub[r]] for r in (1, 2, 3)}
P2 = np.array(list(itertools.combinations(range(V), 2))); P3 = np.array(list(itertools.combinations(range(V), 3)))
p2f = P2[:, 0] * V + P2[:, 1]; p3f = (P3[:, 0] * V + P3[:, 1]) * V + P3[:, 2]
t3e = [P3[:, 0] * V + P3[:, 1], P3[:, 0] * V + P3[:, 2], P3[:, 1] * V + P3[:, 2]]
f_b = lambda h: h * (2 * b + 1 - h) // 2

def evaluate(C):
    M = C[F]; s = np.sign(np.linalg.det(M))
    u = rng.standard_normal(4)
    lam = np.linalg.solve(M.transpose(0, 2, 1), np.broadcast_to(u, (NF, 4))[..., None])[..., 0]
    if np.abs(lam).min() < 1e-9: return None
    nb = ((lam < 0) * np.array([1, 2, 4, 8])).sum(1)
    deg = int(s[nb == 0].sum())
    out = {'deg': deg}
    if target in ('pair', 'triple'):
        W = {1: np.zeros(V), 2: np.zeros(V * V), 3: np.zeros(V ** 3)}
        for r in (1, 2, 3):
            for m, idx in tabs[r]:
                np.add.at(W[r], idx, s * ((nb & ~m) == 0))
        Sp = W[1][P2[:, 0]] + W[1][P2[:, 1]] - W[2][p2f]
        if target == 'pair':
            a = np.abs(Sp); mx = a.max(); out['val'] = int(round(mx)); out['score'] = (mx, (a >= mx - 0.5).sum(), (a >= mx - 1.5).sum())
        else:
            St = W[1][P3].sum(1) - W[2][t3e[0]] - W[2][t3e[1]] - W[2][t3e[2]] + W[3][p3f]
            a = np.abs(St); mx = a.max(); out['val'] = int(round(mx)); out['score'] = (mx, (a >= mx - 0.5).sum(), (a >= mx - 1.5).sum())
    else:
        _, _, vt = np.linalg.svd(C[P3]); l = vt[:, -1, :]             # normals of all 3-vector hyperplanes
        vals = l @ C.T; onp = np.zeros_like(vals, bool); onp[np.arange(len(P3))[:, None], P3] = True
        if np.abs(vals[~onp]).min() < 1e-9: return None
        up = ((vals > 0) & ~onp).sum(1); h = np.minimum(up, V - 3 - up); hm = int(h.min())
        out['val'] = abs(deg) - f_b(hm); out['hmin'] = hm
        out['score'] = (abs(deg) - f_b(hm), abs(deg), -(h == hm).sum())
    return out

def cyc(n):
    return np.array([[(-1) ** i * c for c in (math.cos(math.pi * i / n), math.sin(math.pi * i / n),
                     math.cos(3 * math.pi * i / n), math.sin(3 * math.pi * i / n))] for i in range(n)])
starts = []
if stored != '-':
    for k, v in json.load(open(stored)).items():
        if len(v) == V: starts.append((k, np.array(v, float)))
starts.append(('cyclic', cyc(V)))
bound = {'pair': 2 * b - 1, 'triple': 3 * b - 3, 'H': 0}[target]
t0 = time.time(); nev = 0; best = (-10 ** 9, None, None); nrestart = 0; hist = {}
while time.time() - t0 < T:
    if nrestart < len(starts):
        nm, C = starts[nrestart]; C = C + 0.01 * rng.standard_normal(C.shape)
    elif nrestart % 3 == 0 and starts:
        nm, C = starts[rng.integers(len(starts))]; C = C + 0.15 * rng.standard_normal(C.shape); nm += '+noise'
    else:
        nm = 'random'; cand = None
        for _ in range(40):
            C0 = rng.standard_normal((V, 4)); r = evaluate(C0 / np.linalg.norm(C0, axis=1)[:, None]); nev += 1
            if r and (cand is None or r['score'] > cand[0]): cand = (r['score'], C0)
        C = cand[1]
    nrestart += 1
    C = C / np.linalg.norm(C, axis=1)[:, None]; cur = evaluate(C); nev += 1
    if cur is None: continue
    stall = 0
    while stall < 600 and time.time() - t0 < T:
        C2 = C.copy(); k = rng.integers(V)
        if rng.random() < 0.15: C2[k] = -C2[k] + 0.05 * rng.standard_normal(4)        # sign-flip move
        else: C2[k] += rng.choice([0.8, 0.3, 0.1, 0.03, 0.01]) * rng.standard_normal(4)
        C2[k] /= np.linalg.norm(C2[k]); r = evaluate(C2); nev += 1
        if r is None: continue
        if r['score'] > cur['score']: stall = 0
        else: stall += 1
        if r['score'] >= cur['score']: C, cur = C2, r
        if cur['val'] > best[0]: best = (cur['val'], C.copy(), dict(cur, start=nm))
    hist[cur['val']] = hist.get(cur['val'], 0) + 1
val, C, info = best
line = f"{target} V={V} b={b} bound={bound}: best value {val} ({'COUNTEREXAMPLE CANDIDATE' if val > bound else 'no counterexample'}) " \
       f"info={ {k: (v if not isinstance(v, tuple) else tuple(float(x) for x in v)) for k, v in info.items()} } | {nev} map evaluations, {nrestart} restarts, " \
       f"final values of climbs {dict(sorted(hist.items()))}"
print(line, flush=True)
if val > bound or val == bound:
    Ci = np.round(C * 2000).astype(int).tolist()
    print('   BEST_MAP', json.dumps(Ci), flush=True)
