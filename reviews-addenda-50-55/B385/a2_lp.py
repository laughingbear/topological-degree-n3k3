# B385: SEARCH (float LP, then exact confirmation on the rationalised output) for the honeycomb walk with A = 2 and R = 4, 5, 6
import numpy as np, math, sys, time, json
from fractions import Fraction as Fr
from scipy.optimize import linprog
from geom import *
rng = np.random.default_rng(385)
def try_one(A, R, ang, th):
    w, A, B, C = honey_walk(A, R); m = A+B+C
    z = [(math.cos(a), math.sin(a)) for a in ang]
    W = [to_idx(x, A, B) for x in w]
    rows = []
    for T, t in zip(W, th):
        i, j, k = T; OT = O(z, i, j, k)
        for l in range(m):
            if l in T: continue
            c = np.zeros(m)
            c[l] = 1.0; c[i] = -O(z, l, j, k)/OT; c[j] = -O(z, i, l, k)/OT; c[k] = -O(z, i, j, l)/OT
            rows.append(np.concatenate([-c, -t*c, [1.0]]))   # -(H) + margin <= 0
    Aub = np.array(rows); bub = np.zeros(len(rows))
    cost = np.zeros(2*m+1); cost[-1] = -1
    res = linprog(cost, A_ub=Aub, b_ub=bub, bounds=[(-1, 1)]*(2*m)+[(0, 1)], method="highs")
    if res.status != 0: return None
    return res.x[-1], res.x[:m], res.x[m:2*m], W
def exact_ok(ang, s, d, th, W, A, B):
    zq = [(Fr(math.cos(a)), Fr(math.sin(a))) for a in ang]; sq = [Fr(float(v)) for v in s]; dq = [Fr(float(v)) for v in d]
    if not strictly_convex(zq): return False
    for T, t in zip(W, th):
        iv = life(zq, sq, dq, T); t = Fr(float(t))
        if iv is None or not ((iv[0] is None or iv[0] < t) and (iv[1] is None or t < iv[1])): return False
    sw = [T for _, T in central_sweep(zq, sq, dq, A, A+B)]
    it = iter(sw); return all(any(x == y for y in it) for x in W), len(sw)
t0 = time.time()
for R in (4, 5, 6):
    A = 2; C = 2*R-1; B = A+C; m = A+B+C; nw = len(honey_walk(A, R)[0])
    th = np.linspace(-1, 1, nw)
    best = (0, None); n = 0
    while time.time()-t0 < 40*(R-3) and n < 400:
        n += 1
        mode = n % 2
        if mode == 0: ang = np.sort(rng.uniform(0, 2*math.pi, m))
        else:   # X_1, X_2 close together, the rest spread
            rest = np.sort(rng.uniform(0.3, 2*math.pi-0.3, m-2)); ang = np.concatenate([[0.0, rng.uniform(0.01, 0.1)], rest])
        r = try_one(A, R, ang, th)
        if r and r[0] > best[0]: best = (r[0], (ang, r[1], r[2], r[3], mode))
        if best[0] > 1e-4: break
    if best[1] is None: print("A=2 R=%d m=%d walk %d: no LP solution with positive margin in %d starts" % (R, m, nw, n)); continue
    ang, s, d, W, mode = best[1]
    ex = exact_ok(ang, s, d, th, W, A, B)
    print("A=2 R=%d m=%d walk of %d central triangles: LP margin %.2e after %d starts (start type %d); EXACT on rationalised data (whole walk at listed times, subsequence of sweep, sweep length): %s" % (R, m, nw, best[0], n, mode, ex))
    json.dump(dict(A=A, R=R, ang=list(map(float, ang)), s=list(map(float, s)), d=list(map(float, d)), th=list(map(float, th))), open("a2_R%d.json" % R, "w"))
print("time", round(time.time()-t0, 1))
