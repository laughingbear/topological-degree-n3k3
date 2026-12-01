# Targeted attack on (H) via Corollary A2: maps in which exactly h vectors lie in the open half-space {x4 > 0}
# (all others in {x4 < 0}).  Then deg = S(U) and (H) [extended from 3-vector hyperplanes by continuity] predicts |deg| <= f_b(h).
# Hill-climb |deg| in this family.   python3 attack_h.py V h seconds seed
import sys, time, json, math, itertools
import numpy as np
V, h, T, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
rng = np.random.default_rng(seed); b = (V - 3) // 2; f = h * (2 * b + 1 - h) // 2
F = np.array([(i, (i + 1) % V, j, (j + 1) % V) for i in range(V) for j in range(i + 1, V) if not ({i, (i + 1) % V} & {j, (j + 1) % V})])
def deg(C):
    M = C[F]; s = np.sign(np.linalg.det(M)); u = rng.standard_normal(4)
    lam = np.linalg.solve(M.transpose(0, 2, 1), np.broadcast_to(u, (len(F), 4))[..., None])[..., 0]
    if np.abs(lam).min() < 1e-9: return None
    return int(s[(lam > 0).all(1)].sum())
def fix(C, U):
    C = C.copy(); sg = -np.ones(V); sg[list(U)] = 1
    C[:, 3] = sg * (np.abs(C[:, 3]) + 1e-3); return C / np.linalg.norm(C, axis=1)[:, None]
t0 = time.time(); best = (-1, None, None); nev = 0; nres = 0; hist = {}
while time.time() - t0 < T:
    U = tuple(sorted(rng.choice(V, h, replace=False).tolist())); nres += 1
    cand = None
    for _ in range(30):
        C = fix(rng.standard_normal((V, 4)), U); d = deg(C); nev += 1
        if d is not None and (cand is None or abs(d) > cand[0]): cand = (abs(d), C)
    cur, C = cand; stall = 0
    while stall < 1500 and time.time() - t0 < T:
        C2 = C.copy(); k = rng.integers(V); C2[k] += rng.choice([0.8, 0.3, 0.1, 0.03]) * rng.standard_normal(4)
        C2 = fix(C2, U); d = deg(C2); nev += 1
        if d is None: continue
        if abs(d) > cur: stall = 0
        else: stall += 1
        if abs(d) >= cur: C, cur = C2, abs(d)
    hist[cur] = hist.get(cur, 0) + 1
    if cur > best[0]: best = (cur, C, U)
print(f"V={V} b={b} h={h}: f_b(h)={f}; best |deg| found {best[0]} ({'COUNTEREXAMPLE CANDIDATE' if best[0] > f else 'no counterexample'}); "
      f"{nev} evaluations, {nres} climbs, final |deg| of climbs {dict(sorted(hist.items()))}", flush=True)
if best[0] >= f: print('   BEST_MAP', json.dumps({'U': list(best[2]), 'C': np.round(best[1] * 3000).astype(int).tolist()}), flush=True)
