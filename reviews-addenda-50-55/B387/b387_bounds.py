# B387: the hand bounds of the proof (REPORT sections P3, T3, F3), tested exactly on the sizes run.
from fractions import Fraction as F
import b387_rules as B
from b387_proof import chord, eff_tilt
def lhlw(P, i, j, e, th):
    xi, yi, si, di = P[i]; xj, yj, sj, dj = P[j]; xe = P[e][0]
    return chord(xi, si + th*di, xj, sj + th*dj, xe), chord(xi, -yi, xj, -yj, xe)
# claimed bounds: rule -> row name -> function(a_L, A) -> (bound |l_h|, bound |l_w|)
e6 = F(1, 10**6)
def G(a, xb): return 2 + xb * 16**a
BND = {
 'bottom': {1: lambda a, A: (F(16, 1000), F(7, 100)), 2: lambda a, A: (F(1), F(1)),
            3: lambda a, A: (98 + F(2, 10**4) * 4**a, F(8, 1000))},
 'three': {1: lambda a, A: (F(19, 100), F(8193)), 2: lambda a, A: (22 * F(1, 256)**A + F(22, 10**6) * F(1, 16)**A, F(13, 100)),
           3: lambda a, A: (F(17, 1000), F(14, 100)), 4: lambda a, A: (F(24, 1000), F(9, 1000)),
           5: lambda a, A: (F(1124, 10**4) * F(1, 4)**a + F(113, 10**9) * 4**a, F(8, 1000))},
}
BND['four'] = {k + 1: v for k, v in BND['three'].items()}
BND['four'][1] = lambda b, A: (F(264, 100) * F(1, 4)**b + F(33, 10**7) * 4**b, F(8243))
BND['four'][3] = lambda a, A: (22 * F(1, 256)**A + F(28, 10**6) * F(1, 16)**A, F(13, 100))      # |xi| <= 2.5e-6
BND['four'][6] = lambda a, A: (F(1124, 10**4) * F(1, 4)**a + F(142, 10**9) * 4**a, F(8, 1000))
for name, build in (('bottom', B.bottom), ('three', B.three), ('four', B.four)):
    for A in (2, 3, 5, 8, 16, 24, 32):
        P, cyc, M, _, _ = build(A); Zs = [k for k in cyc if k[0] == 'Z']
        ok = True; worst = 0.0; minrel = None
        for tri, th in M:
            i, j, z = tri
            bh, bw = BND[name][z[1]](i[1], A)
            qs = {}
            for e in Zs:
                lh, lw = lhlw(P, i, j, e, th)
                ok &= abs(lh) <= bh and abs(lw) <= bw
                worst = max(worst, float(abs(lh) / bh), float(abs(lw) / bw))
                qs[e] = eff_tilt(P, i, j, e, th)[0]
            gapq = min(qs[z] - qs[e] for e in Zs if e != z)
            ok &= gapq > 0
        print(f"{name:6s} A={A:2d}: all claimed bounds on |l_h|, |l_w| hold: {ok}; largest (true value)/(bound) = {worst:.3f}")
