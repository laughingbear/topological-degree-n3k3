# B393: Proof 2, identity E against true margins, true (tau, q) inside the certified boxes,
# every hand bound of tables P3, T, F measured (ratio true/bound must be < 1). Exact fractions.
from fractions import Fraction as F
import sys
from b393_rules import BUILD
W = F(16 ** 5)
E = lambda k: F(1, 10 ** k)

def run(rule, A):
    cs, mem = BUILD[rule](A)
    idx = {c[0]: c for c in cs}
    Zs = [c for c in cs if c[0][0] == 'Z']
    sh = 1 if rule == 'four' else 0
    worst = {}   # label -> max ratio
    fails = []
    nE = 0
    def rec(label, val, bound):
        r = F(val) / F(bound)
        if label not in worst or r > worst[label]: worst[label] = r
        if not r < 1: fails.append((label, A, float(r)))
    def need(label, cond):
        worst.setdefault(label, F(0))
        if not cond: fails.append((label, A, 'FALSE'))
    for tri, th in mem:
        ci, cj, cz = (idx[t] for t in tri)
        a = tri[0][1]; j = tri[1][1]; delta = j - a; p = tri[2][1]
        H = lambda c: c[3] + th * c[4]
        lam = lambda x: (x - ci[1]) / (cj[1] - ci[1])
        lh = lambda x: H(ci) + (H(cj) - H(ci)) * lam(x)
        lw = lambda x: -ci[2] + (ci[2] - cj[2]) * lam(x)
        q = {}; f = {}; LH = {}; LW = {}
        for c in Zs:
            e = c[0][1]; De = -c[2]; f[e] = -H(c) / De
            LH[e] = lh(c[1]); LW[e] = lw(c[1])
            need('far corner below the line (D_e > l_w)', De > LW[e])
            q[e] = (De * f[e] + LH[e]) / (De - LW[e])
        qp = q[p]
        # identity E against the true margins
        P = [(c[1], c[2], H(c)) for c in (ci, cj, cz)]
        u = [P[1][i] - P[0][i] for i in range(3)]; w = [P[2][i] - P[0][i] for i in range(3)]
        nx = u[1] * w[2] - u[2] * w[1]; ny = u[2] * w[0] - u[0] * w[2]; nz = u[0] * w[1] - u[1] * w[0]
        tau = F(64) ** a * th; v = F(4) ** (-delta)
        ei = 1 + qp + tau; ej = (1 + W * qp) * v ** 4 - tau * v
        sig = (ej - ei) / (2 * v * v + 1); kap = -(ei + sig)
        for c in cs:
            if c[0] in tri: continue
            true = (nx * (c[1] - P[0][0]) + ny * (c[2] - P[0][1]) + nz * (H(c) - P[0][2])) / nz
            if c[0][0] == 'Z':
                form = (qp - q[c[0][1]]) * (-c[2] - LW[c[0][1]])
            else:
                form = (H(c) + qp * (-c[2])) - (lh(c[1]) + qp * lw(c[1]))
                # scaled form P1
                uu = F(4) ** (-(c[0][1] - a))
                if c[0][0] == 'L': sc = (1 + qp) * uu ** 4 + sig * uu ** 2 + tau * uu + kap
                else: sc = (1 + W * qp) * uu ** 4 - 2 * sig * uu ** 2 - tau * uu + kap
                assert sc == F(256) ** a * true
            assert form == true and true > 0
            nE += 1
        mlh = max(abs(x) for x in LH.values()); mlw = max(abs(x) for x in LW.values())
        others = [e for e in q if e != p]
        need('q_p > q_e for every e', all(qp > q[e] for e in others))
        qA = F(1, 64 ** A)
        if rule == 'bottom':
            if p == 1:
                rec('b.row1 |l_h|<0.016', mlh, F(16, 1000)); rec('b.row1 |l_w|<0.07', mlw, F(7, 100))
                rec('b.row1 |q_1|<1.6e-14', abs(qp), 16 * E(15)); need('b.row1 box', abs(qp) <= E(13))
                need('b.row1 q_2,q_3<-700', q[2] < -700 and q[3] < -700)
                need('b.row1 delta,tau', delta == 2 and tau == 1)
            elif p == 2:
                need('b.turn delta,tau', delta == 3 and tau == 8192 and a == 1)
                need('b.turn q_1<q_2, q_3<0<q_2', q[1] < qp and q[3] < 0 < qp)
            else:
                need('b.row3 delta, f_3=tau', delta == 4 and f[3] == tau)
                rec('b.row3 |l_h|<=98+2e-4*4^a', mlh, 98 + 2 * E(4) * 4 ** a); rec('b.row3 |l_w|<0.008', mlw, F(8, 1000))
                rec('b.row3 |q_3/tau-1|<2e-14', abs(qp / tau - 1), 2 * E(14))
                need('b.row3 box', 0 <= 1 / tau <= F(1, 12288) and abs(qp / tau - 1) <= E(12))
                need('b.row3 theta<195.1, tau>=192*64^a', th < F(1951, 10) and tau >= 192 * 64 ** a)
                need('b.row3 q_2<1574+3e-16*4^a', q[2] < 1574 + 3 * E(16) * 4 ** a)
                need('b.row3 q_1<1+1e-15*4^a', q[1] < 1 + E(15) * 4 ** a)
                need('b.row3 competitors below 192*64^a(1-1e-12)<=q_3',
                     max(1574 + 3 * E(16) * 4 ** a, 1 + E(15) * 4 ** a) < 192 * 64 ** a * (1 - E(12)) <= qp)
        else:
            if rule == 'four' and p > 1:
                need('F.old rows: front corner effective tilt < -1', q[1] < -1)
            if rule == 'four' and p == 1:
                b = a
                need('F.front delta', delta == -1 and f[1] == F(64 ** b, 160000000))
                rec('F.front |l_h|', mlh, F(264, 100) / 4 ** b + F(33, 10 ** 7) * 4 ** b); rec('F.front |l_w|<=8243', mlw, 8243)
                rec('F.front |q/f-1|<1e-9', abs(qp / f[1] - 1), E(9))
                need('F.front others q_e<1e-9<q', all(q[e] < E(9) for e in others) and qp > E(9))
                need('F.front box', 0 <= 1 / qp <= 39063 and -40000100 <= tau / qp <= -39999900)
                continue
            r = p - sh
            cb = (22 * E(6), 113 * E(9)) if rule == 'three' else (28 * E(6), 142 * E(9))
            rec('T.all |l_w|<8193 (%s)' % rule, mlw, 8193)
            old = [e for e in others if not (rule == 'four' and e == 1)]
            if r == 1:
                need('T.row1 delta,tau', delta == 0 and tau == -12)
                rec('T.row1 |l_h|<=0.19 (%s)' % rule, mlh, F(19, 100))
                rec('T.row1 |q_1-f_1|<2.1e-13*64^-A (%s)' % rule, abs(qp - f[p]), 21 * E(14) * qA)
                need('T.row1 competitors q_e<2e-13*64^-A<1.19e-8*64^-A<=q_1 (%s)' % rule,
                     all(q[e] < 2 * E(13) * qA for e in old) and 119 * E(10) * qA <= qp)
                for e in old: rec('T.row1 competitor q_e/(2e-13*64^-A) (%s)' % rule, q[e], 2 * E(13) * qA)
                need('T.row1 box', 0 <= qp <= 2 * E(10))
            elif r == 2:
                need('T.turn1 delta,tau', delta == 1 and tau == 8 and a == A)
                rec('T.turn1 |l_h| (%s)' % rule, mlh, 22 * F(1, 256 ** A) + cb[0] * F(1, 16 ** A))
                rec('T.turn1 |l_w|<=0.13 (%s)' % rule, mlw, F(13, 100))
                rec('T.turn1 |q_2|<4e-16*64^-A (%s)' % rule, abs(qp), 4 * E(16) * qA)
                for e in (1 + sh, 3 + sh): rec('T.turn1 corrections<1e-15*64^-A (%s)' % rule, abs(q[e] - f[e]), E(15) * qA)
                need('T.turn1 f values', f[1 + sh] == -8 * E(9) * qA and f[3 + sh] == -24 * E(9) * qA and f[4 + sh] < -F(5, 100) and f[5 + sh] < 0)
                need('T.turn1 box', abs(qp) <= E(12))
            elif r == 3:
                need('T.row3 delta,tau', delta == 2 and tau == 1)
                rec('T.row3 |l_h|<=0.017 (%s)' % rule, mlh, F(17, 1000)); rec('T.row3 |l_w|<=0.14 (%s)' % rule, mlw, F(14, 100))
                need('T.row3 32e-9*64^-A<=f_3<=1.6e-11', 32 * E(9) * qA <= f[p] <= 16 * E(12))
                for e in (1 + sh, 2 + sh, 3 + sh): rec('T.row3 correction<2e-14*64^-A (%s)' % rule, abs(q[e] - f[e]), 2 * E(14) * qA)
                need('T.row3 f_4<=-0.013, f_5<0', f[4 + sh] <= -F(13, 1000) and f[5 + sh] < 0)
                need('T.row3 box', -E(12) <= qp <= E(10))
            elif r == 4:
                need('T.turn2 delta,tau', delta == 3 and tau == F(192, 100) and a == 1)
                rec('T.turn2 |l_h|<=0.024 (%s)' % rule, mlh, F(24, 1000)); rec('T.turn2 |l_w|<=0.009 (%s)' % rule, mlw, F(9, 1000))
                rec('T.turn2 correction<1e-15 (%s)' % rule, abs(qp - F(3, 100)), E(15))
                need('T.turn2 f_1,f_2,f_3<=3e-11, f_5<0', all(f[e + sh] <= 3 * E(11) for e in (1, 2, 3)) and f[5 + sh] < 0)
                need('T.turn2 box', abs(qp - F(3, 100)) <= E(9))
            else:
                need('T.row5 delta, f_5=64^(a-1)', delta == 4 and f[p] == F(64) ** (a - 1))
                rec('T.row5 |l_h| (%s)' % rule, mlh, F(1124, 10000) / 4 ** a + cb[1] * 4 ** a)
                rec('T.row5 |l_w|<=0.008 (%s)' % rule, mlw, F(8, 1000))
                rec('T.row5 |q_5-f_5|<1e-13 (%s)' % rule, abs(qp - f[p]), E(13))
                need('T.row5 q_4<0.062, q_123<1e-9, q_5>0.99', q[4 + sh] < F(62, 1000) and all(q[e + sh] < E(9) for e in (1, 2, 3)) and qp > F(99, 100))
                need('T.row5 box', 0 <= 1 / qp <= 1 + E(9) and F(256, 100) * (1 - E(9)) <= tau / qp <= (F(256, 100) + F(1, 64)) * (1 + E(9)))
    return worst, fails, nE

if __name__ == '__main__':
    As = [int(x) for x in sys.argv[1:]] or [2, 3, 5, 8, 13, 21, 40]
    tot = {}; allf = []
    for rule in ('bottom', 'three', 'four'):
        for A in ([1] if rule == 'bottom' and 1 not in As and len(As) > 1 else []) + As:
            w, fl, nE = run(rule, A)
            print(rule, 'A=%d' % A, 'identity E and scaled form P1 equal to the true margin on', nE, 'margins; bound failures:', len(fl))
            for x in fl[:6]: print('    FAIL', x)
            allf += fl
            for k, v in w.items():
                if k not in tot or v > tot[k][0]: tot[k] = (v, A)
            sys.stdout.flush()
    print('--- largest ratio true/bound over all runs (must be < 1; 0 = yes/no test that held) ---')
    for k in sorted(tot): print('  %-62s %.4g  (A=%d)' % (k, float(tot[k][0]), tot[k][1]))
    print('total bound failures:', len(allf))
