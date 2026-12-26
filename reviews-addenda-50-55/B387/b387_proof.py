# B387: certificates for "bottom-turn rule for ALL A" + exact test of the finite-D form of the limit statement.
import sys
from fractions import Fraction as F
import b387_rules as B

def chord(xi, vi, xj, vj, x):
    return vi + (vj - vi) * (x - xi) / (xj - xi)

def eff_tilt(P, i, j, e, th):
    """q_e(i,j,theta) = (f_e D_e + l_h(xi_e)) / (D_e - l_w(xi_e));  returns (q, D_e - l_w)"""
    xi, yi, si, di = P[i]; xj, yj, sj, dj = P[j]
    xe, ye, se, de = P[e]
    De = -ye
    fD = -(se + th * de)            # = D_e * f_e(theta)
    lh = chord(xi, si + th * di, xj, sj + th * dj, xe)
    lw = chord(xi, -yi, xj, -yj, xe)
    return (fD + lh) / (De - lw), De - lw

def gap(P, tri, c, th):
    h = lambda k: P[k][2] + th * P[k][3]
    p1, p2, p3 = (P[k] for k in tri); h1, h2, h3 = (h(k) for k in tri)
    o = B.o2(p1, p2, p3)
    ux, uy, uz = p2[0]-p1[0], p2[1]-p1[1], h2-h1
    vx, vy, vz = p3[0]-p1[0], p3[1]-p1[1], h3-h1
    nx, ny, nz = uy*vz-uz*vy, uz*vx-ux*vz, ux*vy-uy*vx
    q = P[c]
    return (nx*(q[0]-p1[0]) + ny*(q[1]-p1[1]) + nz*(h(c)-h1)) / o

# ---------- (1) exact finite-D form of section 1, tested on ALL triples (i, j, Z_c) -------------
def test_limit_form(build, A, thetas):
    P, cyc, M, _, _ = build(A)
    arcs = [k for k in cyc if k[0] != 'Z']; Zs = [k for k in cyc if k[0] == 'Z']
    n = agree = nface = 0
    naive_dis = 0
    for th in thetas:
        for a in range(len(arcs)):
            for b in range(a + 1, len(arcs)):
                i, j = arcs[a], arcs[b]
                qs = {e: eff_tilt(P, i, j, e, th) for e in Zs}
                assert all(v[1] > 0 for v in qs.values())
                for c in Zs:
                    q = qs[c][0]
                    direct = all(gap(P, (i, j, c), k, th) > 0 for k in cyc if k not in (i, j, c))
                    top = all(q > qs[e][0] for e in Zs if e != c)
                    xi, yi, si, di = P[i]; xj, yj, sj, dj = P[j]
                    Hi = si + th*di - q*yi; Hj = sj + th*dj - q*yj
                    edge = all(P[k][2] + th*P[k][3] - q*P[k][1] > chord(xi, Hi, xj, Hj, P[k][0])
                               for k in arcs if k not in (i, j))
                    pred = top and edge
                    n += 1; agree += (pred == direct); nface += direct
                    # naive limit form: f_c largest tilt, hull edge with q = f_c
                    f = {e: -(P[e][2] + th*P[e][3]) / (-P[e][1]) for e in Zs}
                    fc = f[c]
                    Hi2 = si + th*di - fc*yi; Hj2 = sj + th*dj - fc*yj
                    edge2 = all(P[k][2] + th*P[k][3] - fc*P[k][1] > chord(xi, Hi2, xj, Hj2, P[k][0])
                                for k in arcs if k not in (i, j))
                    naive = all(fc > f[e] for e in Zs if e != c) and edge2
                    naive_dis += (naive != direct)
    return n, agree, nface, naive_dis

# ---------- (2) certificates in the scale of the member ------------------------------------------
def polys(aL, bL, aR, bR, delta):
    v = F(1, 4) ** delta
    eta_i = aL + bL; xj = 2 * v * v; eta_j = aR * v**4 + bR * v
    sig = (eta_j - eta_i) / (xj + 1)
    kap = -(eta_i + sig)
    ML = [kap, bL, sig, F(0), aL]          # coefficients of u^0..u^4
    MR = [kap, bR, -2 * sig, F(0), aR]
    return ML, MR, sig, kap

def ev(p, u): return sum(c * u**k for k, c in enumerate(p))

def shift(p, s):          # coefficients of p(s + t) in t
    out = [F(0)] * len(p)
    from math import comb
    for k, c in enumerate(p):
        for r in range(k + 1):
            out[r] += c * comb(k, r) * s ** (k - r)
    return out

def certify(p, own, cmin=None, K=None):
    """p(4^-c) > 0 for every integer c >= cmin (None = all integers), c != own. Returns K used or None."""
    for K in range(max(3, abs(own) + 1), 14):
        ok = all(ev(p, F(1, 4)**c if c >= 0 else F(4)**(-c)) > 0
                 for c in range(-K if cmin is None else max(cmin, -K), K + 1) if c != own)
        if not ok: return None
        big = True
        if cmin is None or cmin < -K:
            sh = shift(p, F(4) ** K); big = sh[0] > 0 and all(c >= 0 for c in sh)
        rev = p[::-1]                                  # u^4 p(1/u)
        sh2 = shift(rev, F(4) ** K); small = sh2[0] > 0 and all(c >= 0 for c in sh2)
        if big and small: return K
    return None

def run_certificates():
    res = {}
    W = F(16 ** 5)
    # Row 1: delta 2, tau 1, q in [-1e-13, 1e-13]
    for q in (-F(1, 10**13), F(1, 10**13)):
        ML, MR, sig, kap = polys(1 + q, F(1), 1 + W*q, F(-1), 2)
        res[('row1', float(q), 'L')] = certify(ML, 0); res[('row1', float(q), 'R')] = certify(MR, 2)
        res[('row1', float(q), 'sigma,kappa')] = (float(sig), float(kap))
    # Row 3 normalised by tau: aL = nu + r, bL = 1, aR = nu + W r, bR = -1; nu in [0, 1/12288], r in [1-1e-12, 1+1e-12]
    for nu in (F(0), F(1, 12288)):
        for r in (1 - F(1, 10**12), 1 + F(1, 10**12)):
            ML, MR, sig, kap = polys(nu + r, F(1), nu + W*r, F(-1), 4)
            res[('row3', float(nu), float(r - 1), 'L')] = certify(ML, 0)
            res[('row3', float(nu), float(r - 1), 'R')] = certify(MR, 4)
            res[('row3', float(nu), float(r - 1), 'sigma,kappa')] = (float(sig), float(kap))
    # Turn: a = 1, theta = 128, tau = 8192, q = exact q_2 (independent of A)
    P, cyc, M, _, _ = B.bottom(2)
    i, j = ('L', 1), ('R', 4)
    q2, den2 = eff_tilt(P, i, j, ('Z', 2), F(128))
    q1, den1 = eff_tilt(P, i, j, ('Z', 1), F(128))
    ML, MR, sig, kap = polys(1 + q2, F(8192), 1 + W*q2, F(-8192), 3)
    res[('turn', 'q2', float(q2))] = (float(q2 - 768), float(q1))
    res[('turn', 'L all c')] = certify(ML, 0); res[('turn', 'R all c')] = certify(MR, 3)
    res[('turn', 'L c>=1')] = certify(ML, 0, cmin=1); res[('turn', 'R c>=2')] = certify(MR, 3, cmin=2)
    res[('turn', 'q2>q1')] = q2 > q1
    # q3 at the turn: numerator = f3*D3 + l_h(xi_3) with f3 = -64^(A+2); l_h(xi_3), l_w(xi_3) do not depend on A
    P3 = B.bottom(3)[0]
    xi3 = P[('Z', 3)][0]
    lh = chord(P[i][0], P[i][2] + 128*P[i][3], P[j][0], P[j][2] + 128*P[j][3], xi3)
    lw = chord(P[i][0], -P[i][1], P[j][0], -P[j][1], xi3)
    res[('turn', 'l_h(xi3), l_w(xi3)')] = (float(lh), float(lw))
    return res

# ---------- (3) the scaled identity against the true margins --------------------------------------
def test_identity(A):
    P, cyc, M, _, _ = B.bottom(A)
    W = F(16**5); n = 0; ok = True; qdev = {}
    for tri, th in M:
        i, j, z = tri; a = i[1]; delta = j[1] - a
        q, _ = eff_tilt(P, i, j, z, th)
        tau = th * 64**a
        ML, MR, sig, kap = polys(1 + q, tau, 1 + W*q, -tau, delta)
        for k in cyc:
            if k in tri: continue
            g = gap(P, tri, k, th)
            if k[0] == 'L':
                c = k[1] - a; u = F(1, 4)**c if c >= 0 else F(4)**(-c)
                ok &= (g == ev(ML, u) / 256**a)
            elif k[0] == 'R':
                c = k[1] - a; u = F(1, 4)**c if c >= 0 else F(4)**(-c)
                ok &= (g == ev(MR, u) / 256**a)
            else:
                qe, den = eff_tilt(P, i, j, k, th)
                ok &= (den > 0) and ((g > 0) == (q > qe)) and (g == (q - qe) * den)
            n += 1
        f = -(P[z][2] + th*P[z][3]) / (-P[z][1])
        row = z[1]
        if row == 1: dev = abs(q)
        elif row == 3: dev = abs(q / tau - 1)
        else: dev = abs(q - 768)
        qdev[row] = max(qdev.get(row, 0), dev)
    return n, ok, {k: float(v) for k, v in qdev.items()}

if __name__ == '__main__':
    print('== certificates (value = K of the certificate, None = FAILED) ==')
    for k, v in run_certificates().items(): print('  ', k, v)
    print('== scaled identity vs true margins, bottom rule ==')
    for A in (2, 3, 5, 8, 16, 24):
        print('   A', A, test_identity(A))
    print('== finite-D form of section 1 on all triples (i,j,Z_c): (tested, agree, faces, naive-limit disagreements) ==')
    for name, build, A in (('bottom', B.bottom, 3), ('bottom', B.bottom, 5), ('three', B.three, 3), ('four', B.four, 3)):
        P, cyc, M, _, _ = build(A)
        ts = sorted(set([t for _, t in M] + [(M[k][1] + M[k+1][1]) / 2 for k in range(len(M) - 1)]
                        + [M[0][1] - 1, M[-1][1] + 1, F(0), F(64), F(192), F(1, 50), F(1, 25), -F(1, 4)]))
        print('  ', name, A, 'thetas', len(ts), test_limit_form(build, A, ts))
