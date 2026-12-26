# B393: recomputation of the certificates and intermediate claims of the two proofs (exact fractions).
from fractions import Fraction as F
from math import comb
import sys
from b393_rules import BUILD

def shift(p, k):  # coefficients (ascending) of p(k + t)
    n = len(p); out = [F(0)] * n
    for i, c in enumerate(p):
        for j in range(i + 1):
            out[j] += c * comb(i, j) * F(k) ** (i - j)
    return out

def ev(p, u):
    r = F(0)
    for c in reversed(p): r = r * u + c
    return r

def tail_ok(p, k):
    s = shift(p, k)
    return all(c >= 0 for c in s) and s[0] > 0

def cert(p, c0, cmin=None, Kmax=8):
    """smallest K such that p(4^-c)>0 is certified for every integer c != c0 (c >= cmin if given)"""
    for K in range(1, Kmax + 1):
        ok = True
        for c in range(-K, K + 1):
            if c == c0 or (cmin is not None and c < cmin): continue
            if ev(p, F(4) ** (-c)) <= 0: ok = False
        if cmin is None and not tail_ok(p, 4 ** K): ok = False      # u >= 4^K  (c <= -K)
        if not tail_ok(list(reversed(p)), 4 ** K): ok = False       # u <= 4^-K (c >= K)
        if ok and abs(c0) < K: return K
    return None

def quartics(A1, T, B1, v):
    """heights in the scale of the member: left u^4*A1 + T*u at xi=-u^2, right B1*u^4 - T*u at xi=2u^2;
       member = (left u=1, right u=v). returns M_L, M_R (ascending coefficients), sigma, kappa"""
    ei = A1 + T; ej = B1 * v ** 4 - T * v
    sig = (ej - ei) / (2 * v * v + 1); kap = -(ei + sig)
    return [kap, T, sig, F(0), A1], [kap, -T, -2 * sig, F(0), B1], sig, kap

W = F(16 ** 5)
print('=== PART A: Proof 1 (two-row rule) ===')
rows1 = {'row1': (0, F(-12)), 'turn': (1, F(8)), 'row3': (2, F(1))}
minratio = None
for nm, (delta, tau) in rows1.items():
    v = F(1, 4 ** delta)
    mL, mR, sig, kap = quartics(F(1), tau, F(1), v)
    xij = 2 * v * v
    PL = [-xij, F(0), xij - 1, F(0), F(1)]            # (w^2-1)(w^2+xij)
    PR = [-xij, F(0), 2 - 2 * xij, F(0), F(4)]        # (2w^2+1)(2w^2-xij)
    print(nm, 'delta', delta, 'tau', tau, 'sigma', sig, 'kappa', kap)
    for side, m, P, c0 in (('L', mL, PL, 0), ('R', mR, PR, delta)):
        # own corner is a root of m and of P
        assert ev(m, F(4) ** (-c0)) == 0 and ev(P, F(4) ** (-c0)) == 0
        worst = None; allpos = True
        for c in range(-4, 5):
            if c == c0: continue
            w = F(4) ** (-c); mv = ev(m, w); Pv = ev(P, w)
            if mv - abs(Pv) / 1000 <= 0: allpos = False
            r = mv / abs(Pv)
            if worst is None or r < worst[0]: worst = (r, c)
        # tail w>=256: P>=0 there (checked by its own shifted coefficients), polynomial m-P/1000
        Ppos = all(c >= 0 for c in shift(P, 256))
        hi = tail_ok([a - b / 1000 for a, b in zip(m, P)], 256)
        # tail w<=1/256: P<=0 there: -u^4 P(1/u) has shifted coefficients >=0; polynomial m+P/1000 reversed
        Pneg = all(c >= 0 for c in shift([-x for x in reversed(P)], 256))
        lo = tail_ok(list(reversed([a + b / 1000 for a, b in zip(m, P)])), 256)
        print('  side', side, 'm =', [str(x) for x in m], ' evals c=-4..4 positive:', allpos,
              ' min m/|P| = %.6f at c=%d' % (float(worst[0]), worst[1]), ' P>=0 on w>=256:', Ppos, ' tail hi:', hi,
              ' P<=0 on w<=1/256:', Pneg, ' tail lo:', lo)
        if minratio is None or worst[0] < minratio: minratio = worst[0]
print('smallest ratio m/|P| over the 48 evaluations: %.6f' % float(minratio))

def planes_and_tests_two(A):
    cs, mem = BUILD['two'](A)
    idx = {c[0]: c for c in cs}
    Lg = F(1000 * 64 ** A); e = F(1, 64 ** A) / 100
    maxbeta = F(0); n = 0; p34 = True
    for tri, th in mem:
        ci, cj, cz = (idx[t] for t in tri)
        a = tri[0][1]
        H = lambda c: c[3] + th * c[4]
        l = lambda x: H(ci) + (H(cj) - H(ci)) * (x - ci[1]) / (cj[1] - ci[1])
        yij = lambda x: ci[2] + (cj[2] - ci[2]) * (x - ci[1]) / (cj[1] - ci[1])
        g = lambda c: H(c) - l(c[1]); Dd = lambda c: c[2] - yij(c[1])
        beta = g(cz) / Dd(cz)
        assert ci[1] < -e and e < cj[1]
        assert abs(beta) < 2 / (Lg - 1)
        maxbeta = max(maxbeta, abs(beta))
        # true margin by an independent route (3x3 solve via cross product)
        P = [(c[1], c[2], H(c)) for c in (ci, cj, cz)]
        u = [P[1][i] - P[0][i] for i in range(3)]; w = [P[2][i] - P[0][i] for i in range(3)]
        nx = u[1] * w[2] - u[2] * w[1]; ny = u[2] * w[0] - u[0] * w[2]; nz = u[0] * w[1] - u[1] * w[0]
        for c in cs:
            if c[0] in tri: continue
            true = (nx * (c[1] - P[0][0]) + ny * (c[2] - P[0][1]) + nz * (H(c) - P[0][2])) / nz
            if c[0][0] == 'Z':
                form = g(c) - g(cz) * Dd(c) / Dd(cz)
                # P3 / P4 sign pattern
                if tri[2][1] in (1, 3):
                    if not (g(cz) < 0 < g(c) and Dd(c) / Dd(cz) > 0): p34 = False
                else:
                    if not (g(c) > g(cz) > 0 and 0 < Dd(c) / Dd(cz) < 1): p34 = False
            else:
                form = (H(c) - l(c[1])) + beta * (c[1] - ci[1]) * (c[1] - cj[1]) / 1000
            assert form == true and true > 0
            n += 1
    return maxbeta, n, p34

for A in [1, 2, 3, 5, 8, 13, 21, 40, 64]:
    mb, n, p34 = planes_and_tests_two(A)
    Lg = 1000 * 64 ** A
    print('two A=%d: identity P1 equal on %d margins; max|beta| = %.3e; bound 2/(L-1) = %.3e; ratio %.3e; P3/P4 sign pattern holds: %s'
          % (A, n, float(mb), 2 / (Lg - 1), float(mb * (Lg - 1) / 2), p34))
    sys.stdout.flush()

print()
print('=== PART B: Proof 2 certificates (boxes) ===')
def box_cert(label, delta, vecs, cmin=None, c0L=0):
    v = F(4) ** (-delta); ks = []
    for vec in vecs:
        mL, mR, sig, kap = quartics(vec[0], vec[1], vec[2], v)
        ks.append((cert(mL, 0, cmin), cert(mR, delta, None if cmin is None else cmin)))
    print(label, 'delta', delta, 'box corners', len(vecs), 'K found (left,right) per corner:', ks,
          'ALL PASS' if all(k[0] and k[1] for k in ks) else 'FAIL')
    return ks

plain = lambda tau, q: (1 + q, tau, 1 + W * q)
bytau = lambda nu, r: (nu + r, F(1), nu + W * r)
byq = lambda mu, t: (mu + 1, t, mu + W)
E = lambda k: F(1, 10 ** k)

# bottom
box_cert('bottom row1 ', 2, [plain(F(1), s * E(13)) for s in (-1, 1)])
cs, mem = BUILD['bottom'](3)
def qvals(cs, tri, th):
    idx = {c[0]: c for c in cs}
    ci, cj = idx[tri[0]], idx[tri[1]]
    out = {}
    for c in cs:
        if c[0][0] != 'Z': continue
        t = (c[1] - ci[1]) / (cj[1] - ci[1])
        hi = ci[3] + th * ci[4]; hj = cj[3] + th * cj[4]
        lh = hi + (hj - hi) * t; lw = -ci[2] + (-cj[2] + ci[2]) * t
        De = -c[2]; f = -(c[3] + th * c[4]) / De
        out[c[0][1]] = ((De * f + lh) / (De - lw), f, lh, lw, De)
    return out
q2s = set()
for A in (1, 2, 3, 8, 40):
    cs, mem = BUILD['bottom'](A)
    tri, th = [m for m in mem if m[0][2] == ('Z', 2)][0]
    qv = qvals(cs, tri, th); q2s.add(qv[2][0])
    if A == 3:
        print('bottom turn: q_2 - 768 = %.4e, q_1 = %.4e, l_h(xi_3) = %.5f, l_w(xi_3) = %.6f' %
              (float(qv[2][0] - 768), float(qv[1][0]), float(qv[3][2]), float(qv[3][3])))
print('bottom turn q_2 the same rational number for A = 1, 2, 3, 8, 40:', len(q2s) == 1)
q2 = q2s.pop()
box_cert('bottom turn (all integers c)', 3, [plain(F(8192), q2)])
box_cert('bottom turn (c >= 0 only)   ', 3, [plain(F(8192), q2)], cmin=0)
box_cert('bottom row3 ', 4, [bytau(nu, r) for nu in (F(0), F(1, 12288)) for r in (1 - E(12), 1 + E(12))])
# three
box_cert('three row1  ', 0, [plain(F(-12), q) for q in (F(0), 2 * E(10))])
box_cert('three turn1 ', 1, [plain(F(8), q) for q in (-E(12), E(12))])
box_cert('three row3  ', 2, [plain(F(1), q) for q in (-E(12), E(10))])
box_cert('three turn2 (c >= 0 only)', 3, [plain(F(192, 100), q) for q in (F(3, 100) - E(9), F(3, 100) + E(9))], cmin=0)
box_cert('three turn2 (all integers c)', 3, [plain(F(192, 100), q) for q in (F(3, 100) - E(9), F(3, 100) + E(9))])
box_cert('three row5  ', 4, [byq(mu, t) for mu in (F(0), 1 + E(9)) for t in (F(256, 100) * (1 - E(9)), (F(256, 100) + F(1, 64)) * (1 + E(9)))])
# four, front row: member (L_b, R_(b-1)), delta = -1
box_cert('four front  ', -1, [byq(mu, t) for mu in (F(0), F(39063)) for t in (F(-40000100), F(-39999900))])
# is the front-row certificate needed for all integers c? real range: left c = a'-b in 1-b..A-b, right c = j-b
