# B387: three-row and four-row rules in the scale of the member: (1) arc certificates on parameter boxes (all integer c unless said),
# (2) EXACT test for the sizes run that every member's exact parameters lie in its box and that the scaled identity holds.
from fractions import Fraction as F
import b387_rules as B
from b387_proof import polys, certify, eff_tilt, gap, ev
W = F(16**5)
e9 = F(1, 10**9)
# boxes: name -> (delta, own index of right corner, list of (aL,bL,aR,bR) vertices, cmin_left, cmin_right)
def box_q(tau, qlo, qhi):            # unnormalised: aL = 1+q, bL = tau, aR = 1+W q, bR = -tau
    return [(1 + q, F(tau), 1 + W*q, -F(tau)) for q in (qlo, qhi)]
def box_mu_t(mulo, muhi, tlo, thi):  # normalised by q: aL = mu+1, bL = t, aR = mu+W, bR = -t   (mu = 1/q, t = tau/q)
    return [(mu + 1, t, mu + W, -t) for mu in (mulo, muhi) for t in (tlo, thi)]
BOX = {
 'front': (-1, box_mu_t(F(0), F(39063), -F(40000100), -F(39999900)), None, None),
 'row1':  (0, box_q(-12, F(0), F(2, 10**10)), None, None),
 'turn1': (1, box_q(8, -F(1, 10**12), F(1, 10**12)), None, None),
 'row3':  (2, box_q(1, -F(1, 10**12), F(1, 10**10)), None, None),
 'turn2': (3, box_q(F(192, 100), F(3, 100) - e9, F(3, 100) + e9), 0, 0),
 'row5':  (4, box_mu_t(F(0), 1 + e9, F(64, 25)*(1 - e9), (F(64, 25) + F(1, 64))*(1 + e9)), None, None),
}
def run_boxes():
    for name, (delta, verts, cL, cR) in BOX.items():
        out = []
        for v in verts:
            ML, MR, sig, kap = polys(*v, delta)
            out.append((certify(ML, 0, cmin=cL), certify(MR, delta, cmin=cR)))
        print(f"   {name:6s} delta={delta:2d} vertices={len(verts)} certificates (K left, K right) per vertex: {out}")

def in_hull_q(q, lo, hi): return lo <= q <= hi

def test(build, A, four):
    P, cyc, M, _, _ = build(A)
    off = 1 if four else 0
    names = {1 + off: 'row1', 2 + off: 'turn1', 3 + off: 'row3', 4 + off: 'turn2', 5 + off: 'row5'}
    if four: names[1] = 'front'
    ok_id = True; ok_box = True; n = 0
    for tri, th in M:
        i, j, z = tri; a = i[1]; delta = j[1] - a; nm = names[z[1]]
        assert delta == BOX[nm][0]
        q, _ = eff_tilt(P, i, j, z, th); tau = th * 64**a
        ML, MR, sig, kap = polys(1 + q, tau, 1 + W*q, -tau, delta)
        for k in cyc:
            if k in tri: continue
            g = gap(P, tri, k, th); n += 1
            if k[0] in 'LR':
                c = k[1] - a; u = F(1, 4)**c if c >= 0 else F(4)**(-c)
                ok_id &= (g == ev(ML if k[0] == 'L' else MR, u) / 256**a)
            else:
                qe, den = eff_tilt(P, i, j, k, th)
                ok_id &= den > 0 and g == (q - qe) * den and g > 0
        if nm in ('row1', 'turn1', 'row3', 'turn2'):
            v = BOX[nm][1]; qlo = v[0][0] - 1; qhi = v[1][0] - 1
            ok_box &= (v[0][1] == tau) and qlo <= q <= qhi
        else:
            v = BOX[nm][1]; mu = 1 / q; t = tau / q
            ok_box &= q > 0 and v[0][0] - 1 <= mu <= v[-1][0] - 1 and v[0][1] <= t <= v[-1][1]
    return n, ok_id, ok_box

if __name__ == '__main__':
    print('== arc certificates on the parameter boxes (None = FAILED) ==')
    run_boxes()
    print('== exact: scaled identity holds, far-corner margins = (q - q_e)(D_e - l_w) > 0, member parameters inside the boxes ==')
    for A in (2, 3, 5, 8, 16, 24, 32):
        print('   three A', A, test(B.three, A, False), '  four A', A, test(B.four, A, True))
