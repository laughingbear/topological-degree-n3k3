# Referee's independent check of F4 / statement (U): for every 3-vector hyperplane with smaller side h >= 2, find a
# direction d in the hyperplane, pushed towards the small side, lying in <= f_b(h) open facet cones.
# Search in floats (flag directions + random directions + local refinement); every witness is then re-evaluated in EXACT
# integer arithmetic at u = K*(alpha C_x + beta C_y + gamma C_z) + C_p (integers alpha,beta,gamma; p in U) for K = 10^9 and 10^15.
import sys, json, itertools, random
import numpy as np
sys.path.insert(0, '/home/claude/ref')
from td import *
D = sys.argv[1]; names = sys.argv[2].split(',')
maps = json.load(open(D + '/umaps.json')); rng = np.random.default_rng(11)
for name in names:
    m = Map(maps[name]); V, b = m.V, m.b
    Cf = np.array(maps[name], float); Cf /= np.linalg.norm(Cf, axis=1)[:, None]
    scale = np.linalg.norm(np.array(maps[name], float), axis=1)
    Minv = np.linalg.inv(Cf[m.FA].transpose(0, 2, 1))
    def cover(Dirs):
        lam = np.einsum('fij,nj->nfi', Minv, Dirs); return (lam > 0).all(2).sum(1)
    worst = {}; tie_other = 0; nh = 0; exact_fail = 0
    for hyp in itertools.combinations(range(V), 3):
        l = cross4(*[m.C[x] for x in hyp])
        side = [dot(l, m.C[x]) for x in range(V)]
        up = [x for x in range(V) if side[x] > 0]; dn = [x for x in range(V) if side[x] < 0]
        sides = [up, dn] if len(up) == len(dn) else [min(up, dn, key=len)]     # in a tie test BOTH sides
        for U in sides:
            h = len(U)
            if h < 2: continue
            nh += 1; f = h * (2 * b + 1 - h) // 2
            B3 = Cf[list(hyp)]
            co = [np.array([s1, 1e-3 * s2, 1e-6 * s3])[list(np.argsort(perm))] for perm in itertools.permutations(range(3))
                  for s1, s2, s3 in itertools.product((1, -1), repeat=3)]
            co += list(rng.standard_normal((1500, 3)))
            co = np.array(co); push = 1e-9 * Cf[U[0]]
            cv = cover(co @ B3 + push); k = cv.argmin(); best = (int(cv[k]), co[k])
            for it in range(6):                                   # local refinement around the best
                cand = best[1] + 10.0 ** (-1 - it % 3) * rng.standard_normal((300, 3)) * np.abs(best[1]).max()
                cv = cover(cand @ B3 + push); k = cv.argmin()
                if cv[k] < best[0]: best = (int(cv[k]), cand[k])
            # exact re-evaluation
            coef = best[1] / scale[list(hyp)]; coef = coef / np.abs(coef).max()
            ints = [int(round(c * 10 ** 7)) for c in coef]
            vals = []
            for K in (10 ** 9, 10 ** 15):
                u = [K * sum(ints[t] * int(m.C[hyp[t]][j]) for t in range(3)) + int(m.C[U[0]][j]) for j in range(4)]
                try:
                    e = Map(maps[name], big=True).coeff_signs(u); vals.append(int((e > 0).all(1).sum()))
                except ValueError: vals.append(None)
            ex = vals[0] if vals[0] == vals[1] else None
            if ex is None or ex > f: exact_fail += 1
            got = ex if ex is not None else best[0]
            if h not in worst or got - f > worst[h][0]: worst[h] = (got - f, got, f, hyp)
            if len(sides) == 2: tie_other += 1
    print(f"{name}: V {V} b {b} | (hyperplane,side) pairs with h>=2: {nh} (of which in ties: {tie_other}) | "
          f"pairs where my exact witness does NOT show coverage <= f_b(h): {exact_fail} | worst per h (best-found - f, found, f, hyperplane): {dict(sorted(worst.items()))}", flush=True)
