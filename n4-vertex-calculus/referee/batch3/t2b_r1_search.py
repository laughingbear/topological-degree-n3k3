"""R1: search for maps with deg <= D (so the exact conjecture holds) but fixP(v)-fixQ(v) > k^2 at some vertex.
By L1 this is 2deg - w_v > k^2, so it needs deg close to D and w_v small.  Random sampling + a short climb."""
import sys, numpy as np, time
sys.path.insert(0, '/home/claude/ref'); from mylib import *
rng = np.random.default_rng(99)

def worst(C):
    V = len(C); d = degree(C); k = (V - 3) // 2
    ws = [link_degree(C, v, rng=rng) for v in range(V)]
    return d, ws, max(2 * d - w for w in ws)

for V in (7, 9, 11):
    k = (V - 3) // 2; D = D_of(V); found = None; t0 = time.time()
    # climb: maximise 2deg - min_v w_v subject to deg <= D
    best = None
    for start in range(6):
        C = unit(thmC(V) @ np.linalg.qr(rng.standard_normal((4, 4)))[0]) if start % 2 == 0 else random_map(V, rng)
        d, ws, val = worst(C)
        if d > D: continue
        cur = (val, C)
        for it in range(1500):
            C2 = cur[1].copy(); vs = rng.choice(V, rng.integers(1, 3), replace=False)
            C2[vs] += 0.25 * rng.standard_normal((len(vs), 4)); C2 = unit(C2)
            try: d2, ws2, val2 = worst(C2)
            except AssertionError: continue
            if d2 <= D and val2 >= cur[0]:
                cur = (val2, C2)
                if val2 > k * k and (best is None or val2 > best[0]): best = (val2, d2, ws2, C2.copy())
    if best:
        val, d, ws, C = best
        print(f"V={V} k={k} D={D}: FOUND deg={d} <= D with max_v (fixP-fixQ) = 2deg - min w_v = {val} > k^2 = {k*k}; w_v = {ws}")
        np.save(f'/home/claude/ref/r1_counter_V{V}.npy', C)
    else:
        print(f"V={V}: none found in {time.time()-t0:.0f}s")
