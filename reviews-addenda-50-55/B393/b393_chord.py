# B393: the general chord bound |l_v(xi)| <= (|v_i|+|v_j|)(2 + xibar*16^a) of table T, tested on every member, every far corner, v = h and v = w.
from fractions import Fraction as F
from b393_rules import BUILD
for rule, xibar in (('bottom', F(1, 10**6)), ('three', F(2, 10**6)), ('four', F(25, 10**7))):
    n = 0; worst = F(0)
    for A in (1, 2, 3, 5, 8, 13, 21, 40) if rule == 'bottom' else (2, 3, 5, 8, 13, 21, 40):
        cs, mem = BUILD[rule](A); idx = {c[0]: c for c in cs}
        for tri, th in mem:
            ci, cj = idx[tri[0]], idx[tri[1]]; a = tri[0][1]
            assert cj[1] - ci[1] >= F(1, 16 ** a)
            for c in cs:
                if c[0][0] != 'Z': continue
                assert abs(c[1]) <= xibar
                lam = (c[1] - ci[1]) / (cj[1] - ci[1])
                for vi, vj in ((ci[3] + th * ci[4], cj[3] + th * cj[4]), (-ci[2], -cj[2])):
                    val = abs(vi + (vj - vi) * lam); bd = (abs(vi) + abs(vj)) * (2 + xibar * 16 ** a)
                    assert val <= bd; worst = max(worst, val / bd); n += 1
    print('chord bound %-6s: %d cases, all hold, largest true/bound = %.4f' % (rule, n, float(worst)))
