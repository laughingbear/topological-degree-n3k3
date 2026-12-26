from fractions import Fraction as F
import b387_rules as B, b387_proof as Pf
from b387_proof import chord, eff_tilt, gap
for name, build, A in (('bottom', B.bottom, 3), ('bottom', B.bottom, 5), ('three', B.three, 3), ('four', B.four, 3)):
    P, cyc, M, _, _ = build(A)
    arcs = [k for k in cyc if k[0] != 'Z']; Zs = [k for k in cyc if k[0] == 'Z']
    ts = sorted(set([t for _, t in M] + [(M[k][1] + M[k+1][1]) / 2 for k in range(len(M) - 1)]
                    + [M[0][1] - 1, M[-1][1] + 1, F(0), F(64), F(192), F(1, 50), F(1, 25), -F(1, 4)]))
    for th in ts:
        f = {e: -(P[e][2] + th*P[e][3]) / (-P[e][1]) for e in Zs}
        for a in range(len(arcs)):
            for b in range(a+1, len(arcs)):
                i, j = arcs[a], arcs[b]
                for c in Zs:
                    direct = all(gap(P, (i, j, c), k, th) > 0 for k in cyc if k not in (i, j, c))
                    fc = f[c]; xi, yi, si, di = P[i]; xj, yj, sj, dj = P[j]
                    Hi = si + th*di - fc*yi; Hj = sj + th*dj - fc*yj
                    edge = all(P[k][2] + th*P[k][3] - fc*P[k][1] > chord(xi, Hi, xj, Hj, P[k][0]) for k in arcs if k not in (i, j))
                    top = all(fc > f[e] for e in Zs if e != c)
                    if (top and edge) != direct:
                        ties = [e for e in Zs if e != c and f[e] == fc]
                        print(name, A, 'theta', float(th), (i, j, c), 'direct', direct, 'naive top', top, 'edge', edge,
                              'tilts', {e[1]: float(v) for e, v in f.items()}, 'ties with', ties)
