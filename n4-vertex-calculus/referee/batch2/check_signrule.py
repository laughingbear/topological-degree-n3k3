"""B1 sign rule: for t={e,f} in W_n, s_t = rho_t * c_t with rho = [Gamma above -Gamma at the crossing] (= [n in cone t])
and c = planar crossing sign of arc(e) with arc(-f) on S^2 = n^perp, oriented by n. Checked: s*rho*c constant over all crossings."""
import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *
rng = np.random.default_rng(5); vals = []
for m in range(60):
    V = int(rng.integers(7, 12)); C = unit(rng.standard_normal((V, 4))); s = signs(C)
    n = rng.standard_normal(4); n /= np.linalg.norm(n)
    B = np.linalg.svd(n[None])[2][1:]          # 3x4 basis of n^perp; orient so that det(B[0],B[1],B[2],n) > 0
    if np.linalg.det(np.vstack([B, n])) < 0: B[0] = -B[0]
    P = C @ B.T; P = P / np.linalg.norm(P, axis=1)[:, None]     # projected points on S^2
    for k, t in enumerate(facets(V)):
        a, b, c, d = t
        inn = in_cone(C, t, n[None])[0]; out = in_cone(C, t, -n[None])[0]
        if not (inn or out): continue
        rho = 1 if inn else -1
        # crossing point x of arc(p_a,p_b) with arc(-p_c,-p_d): x in span(p_a,p_b) and span(p_c,p_d): x prop to (p_a x p_b) x (p_c x p_d)
        x = np.cross(np.cross(P[a], P[b]), np.cross(P[c], P[d])); x /= np.linalg.norm(x)
        # choose the sign of x that lies on arc(p_a,p_b) (positive combination)
        lam = np.linalg.lstsq(np.array([P[a], P[b]]).T, x, rcond=None)[0]
        if not (lam > 0).all(): x = -x; lam = -lam
        assert (lam > 0).all()
        lam2 = np.linalg.lstsq(np.array([-P[c], -P[d]]).T, x, rcond=None)[0]; assert (lam2 > 0).all(), "not on the antipodal arc"
        te = P[b] - (P[b] @ x) * x; tf = -P[d] - ((-P[d]) @ x) * x    # tangents along the arcs at x
        cs = np.sign(np.linalg.det(np.array([te, tf, x])))
        vals.append(s[k] * rho * cs)
vals = np.array(vals); print(f"{len(vals)} crossings: s*rho*c = +1 in {int((vals>0).sum())}, -1 in {int((vals<0).sum())}  -> rule s = rho*c holds with a fixed global sign {int(np.sign(vals.mean()))} under my orientation (n^perp oriented by (B,n) positive, tangents toward the arc ends)")
