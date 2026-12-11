"""H1: lk(Gamma, -Gamma) = 2 deg, computed INDEPENDENTLY of Theorem L: stereographic projection of the geodesic polygons
    to R^3 (arcs sampled finely), then signed crossing count of Gamma over -Gamma in a random planar projection.
H3: numeric check of the pencil-chart criterion for n in T_k and -n in T_k (which sign of the southern chart is right),
    and W_e^+ = p + m, (W_e^+ - h)^+ <= min(p,m).
H4: N' = 2|W cap Q| + deficit - (Vh - 4deg), check Vh = F + [V even] V/2 (record says [V even] V).
F1: flatten the V=13 maximiser along e4, MC M+ -> 18."""
import sys, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/'
rng = np.random.default_rng(2026)

# ---------------- H1 ----------------
def sample_polygon(C, m=80):
    """points along the geodesic polygon C_0 -> C_1 -> ... (closed), m samples per arc, on S^3."""
    V = len(C); pts = []
    for v in range(V):
        a, b = C[v], C[(v + 1) % V]
        for s in np.linspace(0, 1, m, endpoint=False):
            pts.append((1 - s) * a + s * b)
    return unit(np.array(pts))

def stereo(X, R):
    """rotate by R (so projection point = R^T e4 goes to north pole) then stereographic projection from (0,0,0,1)."""
    Y = X @ R.T
    return Y[:, :3] / (1 - Y[:, 3])[:, None]

def crossing_lk(A, B, rng):
    """linking number of closed polylines A, B in R^3 via signed crossings of A over B in a random projection."""
    Q, _ = np.linalg.qr(rng.standard_normal((3, 3)))
    A2 = A @ Q; B2 = B @ Q            # last coordinate = height
    nA, nB = len(A), len(B)
    a0 = A2; a1 = np.roll(A2, -1, 0); b0 = B2; b1 = np.roll(B2, -1, 0)
    da = (a1 - a0)[:, None, :]; db = (b1 - b0)[None, :, :]; d0 = (b0[None] - a0[:, None])
    cross = lambda u, v: u[..., 0] * v[..., 1] - u[..., 1] * v[..., 0]
    den = cross(da, db)
    with np.errstate(divide='ignore', invalid='ignore'):
        t = cross(d0, db) / den; s = cross(d0, da) / den
    hit = (den != 0) & (t > 0) & (t < 1) & (s > 0) & (s < 1)
    ha = a0[:, None, 2] + t * da[..., 2]; hb = b0[None, :, 2] + s * db[..., 2]
    sg = np.sign(den)                                    # orientation of (da, db) in the plane
    over = hit & (ha > hb)
    return int((sg * over).sum())

print("== H1: lk(Gamma, -Gamma) vs 2deg (independent crossing count)")
for V in (6, 7, 8, 9, 11):
    for trial in range(3):
        C = random_map(V, rng); d = degree(C)
        R, _ = np.linalg.qr(rng.standard_normal((4, 4)))
        A = stereo(sample_polygon(C), R); B = stereo(sample_polygon(-C), R)
        lks = [crossing_lk(A, B, rng) for _ in range(3)]
        print(f"  V={V} trial {trial}: 2deg={2*d:4d}  lk(proj) = {lks}")
C = orient(np.load(PK + 'p339/flat_V11_random_s3_or.npy')); d = degree(C)
R, _ = np.linalg.qr(rng.standard_normal((4, 4))); A = stereo(sample_polygon(C), R); B = stereo(sample_polygon(-C), R)
print(f"  P339 V11 maximiser: 2deg={2*d} lk={[crossing_lk(A,B,rng) for _ in range(3)]}")
# Theorem C: lk should be 2D
C = unit(thmC(9)); R, _ = np.linalg.qr(rng.standard_normal((4, 4))); A = stereo(sample_polygon(C), R); B = stereo(sample_polygon(-C), R)
print(f"  ThmC V=9: 2deg={2*degree(C)} lk={[crossing_lk(A,B,rng) for _ in range(3)]}")

# ---------------- H3 ----------------
print("== H3: pencil-chart criterion")
def pencil_check(C, a, n):
    V = len(C); b = (a + 1) % V; h = h_of(V)
    U = np.linalg.qr(np.stack([C[a], C[b]], 1))[0]          # (4,2) ON basis of U = span(a,b)
    # complete to a positive basis (a,b,w1,w2): choose w1,w2 ON in U^perp and fix orientation
    Wp = np.linalg.svd(U.T)[2][2:]                             # (2,4)
    if np.linalg.det(np.stack([C[a], C[b], Wp[0], Wp[1]])) < 0: Wp = Wp[::-1].copy()
    def pencil(x):  # (theta, U-component, w-component norm)
        wc = Wp @ x; return np.arctan2(wc[1], wc[0]), U.T @ x, np.linalg.norm(wc)
    th_n, un, wn = pencil(n); w_th = np.cos(th_n) * Wp[0] + np.sin(th_n) * Wp[1]
    # P_n in the chart: Pi_U(n) / <n, w_theta>   (2-d coordinates in basis U)
    Pn = un / (n @ w_th)
    # sector S_e = cone(a,b) in U-coordinates
    Sa, Sb = U.T @ C[a], U.T @ C[b]
    def in_sector(Q, Pn_shift, sign):      # Q in Pn_shift + sign*S_e ?
        ab = np.linalg.solve(np.stack([Sa, Sb], 1), (Q - Pn_shift) * sign); return (ab > 0).all()
    cols = rows(V)[a]; FA = facet_array(V); s = signs(C)
    res = []
    for k, fi in enumerate(cols):
        t = FA[fi]; oth = [m for m in t if m not in (a, b)]; c, dd = C[oth[0]], C[oth[1]]
        # crossing of arc (c,d) with Sigma_theta (span(a,b,w_theta)): normal of Sigma = w_{theta+pi/2}
        nrm = -np.sin(th_n) * Wp[0] + np.cos(th_n) * Wp[1]
        hc, hd = c @ nrm, dd @ nrm
        inT = in_cone(C, n[None])[fi, 0]; inTm = in_cone(C, -n[None])[fi, 0]
        if hc * hd >= 0:
            res.append((inT, inTm, False, False, None, None)); continue
        z = unit(((abs(hd) * c + abs(hc) * dd))[None])[0]
        north = (z @ w_th) > 0
        Qk = (U.T @ z) / abs(z @ w_th)
        # record's criteria: north: Qk in Pn - S_e ; south (record): Qk in Pn + S_e ; my derivation: Qk in -Pn - S_e
        crit_n = north and in_sector(Qk, Pn, -1)
        crit_s_record = (not north) and in_sector(Qk, Pn, +1)
        crit_s_mine = (not north) and in_sector(Qk, -Pn, -1)
        res.append((inT, inTm, crit_n, crit_s_record, crit_s_mine, north))
    return res
okN = okSrec = okSmine = tot_s = tot_n = 0
for V in (7, 9, 11, 13):
    for _ in range(40):
        C = random_map(V, rng); n = unit(rng.standard_normal((1, 4)))[0]; a = int(rng.integers(V))
        for (inT, inTm, cn, csr, csm, north) in pencil_check(C, a, n):
            if north is None:
                assert not inT and not inTm; continue
            if north: tot_n += 1; okN += (cn == inT) and not inTm
            else:
                tot_s += 1; okSrec += (csr == inTm) and not inT; okSmine += (csm == inTm) and not inT
print(f"  north crossings: record criterion correct {okN}/{tot_n}")
print(f"  south crossings: record criterion (Q in P_n + S_e) correct {okSrec}/{tot_s}; corrected (Q in -(P_n + S_e)) correct {okSmine}/{tot_s}")
# W_e^+ = p + m and (W_e^+ - h)^+ <= min(p,m): p = up-crossings in Delta(n,-e), m = down-crossings in Delta(-n,-e)
viol = 0; eq = 0; cnt = 0
for V in (7, 9, 10, 11, 13):
    h = h_of(V)
    for _ in range(60):
        C = random_map(V, rng); n = unit(rng.standard_normal((1, 4)))[0]; s = signs(C)
        W = W_mask(C, n[None])[:, 0]; Lp = in_cone(C, n[None])[:, 0]; Lm = in_cone(C, -n[None])[:, 0]
        for a in range(V):
            cols = rows(V)[a]
            Wp = int(sum(W[f] and s[f] > 0 for f in cols))
            p = int(sum(Lp[f] and s[f] > 0 for f in cols)); m = int(sum(Lm[f] and s[f] > 0 for f in cols))
            cnt += 1; eq += (Wp == p + m); viol += (max(Wp - h, 0) > min(p, m))
print(f"  rows checked {cnt}: W_e^+ == p+m in {eq}; violations of (W_e^+-h)^+ <= min(p,m): {viol}")

# ---------------- H4 ----------------
print("== H4: accounting identity")
bad_half = bad_full = 0; n_even = 0
for V in (6, 7, 8, 9, 10, 11, 12, 13):
    h = h_of(V); F = V * (V - 3) // 2
    for _ in range(30):
        C = random_map(V, rng); d = degree(C); s = signs(C); n = rng.standard_normal(4)
        W = W_mask(C, n[None])[:, 0]; cnt = row_pos_counts(C, W[:, None], s)[:, 0]
        Np = int(np.maximum(cnt - h, 0).sum()); WQ = int((W & (s < 0)).sum()); dfc = int(np.maximum(h - cnt, 0).sum())
        slack_true = V * h - 4 * d
        slack_half = F + (V % 2 == 0) * V // 2 - 4 * d
        slack_rec = F + (V % 2 == 0) * V - 4 * d
        assert Np == 2 * WQ + dfc - slack_true
        if V % 2 == 0:
            n_even += 1; bad_half += (slack_half != slack_true); bad_full += (slack_rec != slack_true)
print(f"  identity N' = 2|W cap Q| + deficit - (Vh - 4deg) holds on all samples; even-V samples {n_even}:"
      f" 'F + V/2' wrong in {bad_half}, record's 'F + V' wrong in {bad_full}")

# ---------------- F1 ----------------
print("== F1: flatten the V=13 maximiser along e4")
C = orient(np.load(PK + 'p339/flat_V13_random_s5_or.npy')); s = signs(C); e4 = np.array([0, 0, 0, 1.])
W = W_mask(C, e4[None])[:, 0]; print(f"  |W_e4| = {W.sum()}, |W_e4 cap P| = {(W & (s > 0)).sum()}, deg={degree(C)}, q={(s<0).sum()}")
for eps in (1.0, 0.1, 0.01, 0.001, 1e-4):
    Ce = C.copy(); Ce[:, 3] *= eps; Ce = unit(Ce)
    We = W_mask(Ce, e4[None])[:, 0]; se = signs(Ce)
    mu = mc_mu(Ce, N=400000, seed=int(1000 * eps) + 3)
    Mp = mu[se > 0].sum(); Mm = mu[se < 0].sum()
    print(f"  eps={eps:7g}: signs unchanged {(se==s).all()}, W unchanged {(We==W).all()}, deg={degree(Ce)},"
          f" MC M+ = {Mp:.3f}, M- = {Mm:.3f}, M+-M- = {Mp-Mm:.3f}")
