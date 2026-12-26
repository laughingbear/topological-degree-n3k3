# B387: alive windows of the members of the bottom rule (exact intervals from b387_occ), in the scale of the member.
from fractions import Fraction as F
import b387_rules as B, b387_occ as O
for A in (4, 8):
    P, cyc, M, occ = O.occ(B.bottom, A)
    print('A =', A)
    for tri, th in M:
        key = tuple(sorted(tri, key=cyc.index)); lo, hi = occ[key]; a = tri[0][1]; z = tri[2][1]
        if z == 1: print('   row 1', tri[:2], 'alive for theta*64^a in (%.4f, %.4f), member at %.4f' % (lo * 64**a, hi * 64**a, th * 64**a))
        elif z == 2: print('   turn ', tri[:2], 'alive for theta in (%.4f, %.4f), member at %.4f' % (lo, hi, th))
        else:
            r = lambda t: F(64)**(A + 1 - a) * (t - 192) / t
            print('   row 3', tri[:2], 'alive for theta in (192 + %.3e, 192 + %.3e); f_3/(64^a theta) in (%.4f, %.4f), member at %.4f'
                  % (lo - 192, (hi - 192) if hi is not None else float("inf"), r(lo), r(hi) if hi is not None else float("inf"), r(th)))
