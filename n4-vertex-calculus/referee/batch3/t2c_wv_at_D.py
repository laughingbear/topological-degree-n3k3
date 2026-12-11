"""Random walk inside {deg = D} (and {deg = D-1}) starting from rotated Theorem C: what values does w_v take?
(Tests whether deg = D forces w_v = k, which the record's R1 '=>' direction implicitly needs.)"""
import sys, numpy as np, time
sys.path.insert(0, '/home/claude/ref'); from mylib import *
rng = np.random.default_rng(5)
for V in (7, 9, 11):
    k = (V - 3) // 2; D = D_of(V)
    for target in (D, D - 1):
        seen = {}; t0 = time.time()
        C = orient(thmC(V) @ np.linalg.qr(rng.standard_normal((4, 4)))[0])
        if target == D - 1:   # descend to deg = D-1 first
            for _ in range(20000):
                C2 = C.copy(); v = rng.integers(V); C2[v] += 0.3 * rng.standard_normal(4); C2 = unit(C2)
                try: d2 = degree(C2)
                except AssertionError: continue
                if d2 == D - 1: C = C2; break
                if d2 == D: C = C2
        d = degree(C); assert d == target, (d, target)
        nacc = 0; maxval = 0
        while time.time() - t0 < 40:
            C2 = C.copy(); vs = rng.choice(V, rng.integers(1, 3), replace=False); C2[vs] += 0.4 * rng.standard_normal((len(vs), 4)); C2 = unit(C2)
            try: d2 = degree(C2)
            except AssertionError: continue
            if d2 != target: continue
            C = C2; nacc += 1
            ws = tuple(link_degree(C, v, rng=rng) for v in range(V))
            for w in ws: seen[w] = seen.get(w, 0) + 1
            maxval = max(maxval, 2 * d2 - min(ws))
        print(f"V={V} k={k} D={D}: walk in deg={target}: {nacc} accepted moves; w_v value histogram {dict(sorted(seen.items()))};"
              f" max_v (fixP-fixQ) = {maxval} vs k^2 = {k*k}")
