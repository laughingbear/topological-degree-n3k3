# B393: Proof 1, scaled form of P2 against the true margins: 256^a * margin = m(w) + (beta/1000) P(w), and >= m - |P|/1000.
from fractions import Fraction as F
from b393_rules import BUILD
TAB = {1: (0, F(-12), F(8), F(3)), 2: (1, F(8), F(-2815, 288), F(223, 288)), 3: (2, F(1), F(-135167, 66048), F(3071, 66048))}
for A in (1, 2, 3, 5, 8, 13, 21, 40, 64):
    cs, mem = BUILD['two'](A); idx = {c[0]: c for c in cs}; n = 0; minratio = None
    for tri, th in mem:
        ci, cj, cz = (idx[t] for t in tri); a = tri[0][1]
        delta, tau, sig, kap = TAB[tri[2][1]]
        jnum = lambda c: A + 4 - c[0][1]
        assert jnum(cj) - a == delta and th * 64 ** a == tau
        H = lambda c: c[3] + th * c[4]
        l = lambda x: H(ci) + (H(cj) - H(ci)) * (x - ci[1]) / (cj[1] - ci[1])
        yij = lambda x: ci[2] + (cj[2] - ci[2]) * (x - ci[1]) / (cj[1] - ci[1])
        beta = (H(cz) - l(cz[1])) / (cz[2] - yij(cz[1]))
        P3 = [(c[1], c[2], H(c)) for c in (ci, cj, cz)]
        u = [P3[1][i] - P3[0][i] for i in range(3)]; w3 = [P3[2][i] - P3[0][i] for i in range(3)]
        nx = u[1] * w3[2] - u[2] * w3[1]; ny = u[2] * w3[0] - u[0] * w3[2]; nz = u[0] * w3[1] - u[1] * w3[0]
        xij = 2 * F(1, 16 ** delta)
        for c in cs:
            if c[0] in tri or c[0][0] == 'Z': continue
            true = (nx * (c[1] - P3[0][0]) + ny * (c[2] - P3[0][1]) + nz * (H(c) - P3[0][2])) / nz
            if c[0][0] == 'X':
                w = F(4) ** (-(c[0][1] - a)); m = w ** 4 + sig * w * w + tau * w + kap; P = (w * w - 1) * (w * w + xij)
            else:
                w = F(4) ** (-(jnum(c) - a)); m = w ** 4 - 2 * sig * w * w - tau * w + kap; P = (2 * w * w + 1) * (2 * w * w - xij)
            assert 256 ** a * true == m + beta / 1000 * P and m - abs(P) / 1000 > 0
            r = m / abs(P); minratio = r if minratio is None or r < minratio else minratio; n += 1
    print('two A=%d: scaled form equal on %d arc margins; smallest m/|P| among the real corners = %s' % (A, n, 'none' if minratio is None else '%.5f' % float(minratio)))
