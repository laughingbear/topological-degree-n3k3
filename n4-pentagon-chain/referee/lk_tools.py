# lk_tools.py -- referee's tools for real configurations: vectorised sink gains, and a linking number for geodesic polygons on S^3
# that does NOT use sinks: stereographic projection to R^3, fine polyline approximation of the great-circle arcs, then
# (i) the exact signed crossing count of the two polylines in a random planar projection (lk = sum/2) and
# (ii) the Gauss double sum over segment midpoints as an independent check.
import numpy as np, itertools

def sgn_det(M):  # M: (..., 4, 4)
    return np.sign(np.linalg.det(M)).astype(np.int64)

def column_gains(A, J, K):
    """A: (n,4); J, K: (N,4) -> (N,) gains w_A(J_t, K_t) summed over rows 1..n-2, sinks per CLAIMS.md definition."""
    n = A.shape[0]; N = J.shape[0]; out = np.zeros(N, np.int64)
    for i in range(1, n - 1):
        cells = []
        base = [A[i], A[i + 1], None, None]
        def mats(a, b, c, d):  # each of a,b,c,d is either a fixed (4,) vector or an (N,4) array
            cols = [np.broadcast_to(x, (N, 4)) for x in (a, b, c, d)]
            return np.stack(cols, axis=1)
        g = sgn_det(mats(A[i], A[i + 1], J, K))
        r1 = sgn_det(mats(A[0], A[i + 1], J, K)); r2 = sgn_det(mats(A[i], A[0], J, K))
        r3 = sgn_det(mats(A[i], A[i + 1], A[0], K)); r4 = sgn_det(mats(A[i], A[i + 1], J, A[0]))
        ok = (r1 == -g) & (r2 == -g) & (r3 == -g) & (r4 == -g)
        out += np.where(ok, g, 0)
    return out

def sink_sum_closed(A, B):
    """sum_q w_A(B_q, B_{q+1}) over the closed polygon B (Prop. 25.5 says this equals lk(A, -B))."""
    m = B.shape[0]; return int(column_gains(A, B, np.roll(B, -1, axis=0)).sum())

def sink_sum_window(A, C):
    """total gain of the k consecutive columns c_0 -> c_1 -> ... -> c_k"""
    return int(column_gains(A, C[:-1], C[1:]).sum())

# ---------- non-sink linking number ----------
def geodesic_polyline(P, nseg):
    """P: (n,4) unit vectors, closed polygon; returns (n*nseg, 4) points on the short great-circle arcs, closed (no repeat)."""
    pts = []
    for q in range(P.shape[0]):
        a = P[q]; b = P[(q + 1) % P.shape[0]]
        th = np.arccos(np.clip(a @ b, -1, 1)); ts = np.arange(nseg) / nseg
        if th < 1e-12: arc = np.repeat(a[None], nseg, 0)
        else: arc = (np.sin((1 - ts) * th)[:, None] * a + np.sin(ts * th)[:, None] * b) / np.sin(th)
        pts.append(arc)
    X = np.vstack(pts); return X / np.linalg.norm(X, axis=1, keepdims=True)

def stereo(X, pole):
    """stereographic projection of unit vectors X (N,4) from `pole` (unit) to R^3 = pole^perp"""
    Q, _ = np.linalg.qr(np.column_stack([pole, np.eye(4)[:, :3]]))   # orthonormal basis, first column = +-pole
    if Q[:, 0] @ pole < 0: Q[:, 0] = -Q[:, 0]
    if np.linalg.det(Q) < 0: Q[:, 3] = -Q[:, 3]                       # (pole, e1, e2, e3) positively oriented in R^4
    E = Q[:, 1:]                                                      # (4,3) basis of pole^perp
    c = X @ pole; U = X @ E
    return U / (1 - c)[:, None]

def crossing_lk(PA, PB, d):
    """signed crossing count / 2 between closed polylines PA, PB (in R^3), projected along unit direction d"""
    E = np.linalg.qr(np.column_stack([d, np.eye(3)[:, :2]]))[0]
    if E[:, 0] @ d < 0: E[:, 0] = -E[:, 0]
    if np.linalg.det(E) < 0: E[:, 2] = -E[:, 2]                      # (d, e1, e2) positively oriented: (e1, e2, d) too
    e1, e2 = E[:, 1], E[:, 2]
    def proj(P): return np.column_stack([P @ e1, P @ e2]), P @ d
    a2, ah = proj(PA); b2, bh = proj(PB)
    a1, a2n = a2, np.roll(a2, -1, 0); b1, b2n = b2, np.roll(b2, -1, 0)
    da = a2n - a1; db = b2n - b1
    total = 0
    for lo in range(0, len(a1), 512):
        A1 = a1[lo:lo + 512][:, None, :]; DA = da[lo:lo + 512][:, None, :]
        B1 = b1[None, :, :]; DB = db[None, :, :]
        den = DA[..., 0] * DB[..., 1] - DA[..., 1] * DB[..., 0]
        R = B1 - A1
        with np.errstate(divide='ignore', invalid='ignore'):
            s = (R[..., 0] * DB[..., 1] - R[..., 1] * DB[..., 0]) / den
            t = (R[..., 0] * DA[..., 1] - R[..., 1] * DA[..., 0]) / den
        hit = (np.abs(den) > 1e-15) & (s > 0) & (s < 1) & (t > 0) & (t < 1)
        if not hit.any(): continue
        ii, jj = np.nonzero(hit)
        ha = ah[lo + ii] + s[ii, jj] * (np.roll(ah, -1)[lo + ii] - ah[lo + ii])
        hb = bh[jj] + t[ii, jj] * (np.roll(bh, -1)[jj] - bh[jj])
        over = np.sign(ha - hb)                      # +1: A over B
        cr = np.sign(den[ii, jj])                    # orientation of (da, db) in the projection plane
        total += int((over * cr).sum())
    return total / 2

def gauss_lk(PA, PB):
    """Gauss double sum over segments (midpoint rule); check only"""
    ma = (PA + np.roll(PA, -1, 0)) / 2; da = np.roll(PA, -1, 0) - PA
    mb = (PB + np.roll(PB, -1, 0)) / 2; db = np.roll(PB, -1, 0) - PB
    tot = 0.0
    for lo in range(0, len(ma), 256):
        r = ma[lo:lo + 256][:, None, :] - mb[None, :, :]
        cr = np.cross(da[lo:lo + 256][:, None, :], db[None, :, :])
        tot += float((np.einsum('ijk,ijk->ij', r, cr) / np.linalg.norm(r, axis=2) ** 3).sum())
    return tot / (4 * np.pi)

def lk_nonsink(A, B, rng, nseg=240, check=True):
    """linking number of the geodesic polygons A, B on S^3 (rows = unit vectors), by crossing count; returns (lk, consistent)"""
    A = A / np.linalg.norm(A, axis=1, keepdims=True); B = B / np.linalg.norm(B, axis=1, keepdims=True)
    vals = []
    for rep in range(2 if check else 1):
        pole = rng.standard_normal(4); pole /= np.linalg.norm(pole)
        PA = stereo(geodesic_polyline(A, nseg + 37 * rep), pole); PB = stereo(geodesic_polyline(B, nseg + 37 * rep), pole)
        d = rng.standard_normal(3); d /= np.linalg.norm(d)
        vals.append(crossing_lk(PA, PB, d))
        if check and rep == 0: vals.append(round(gauss_lk(PA, PB)))
    return vals[0], all(abs(v - vals[0]) < 1e-9 for v in vals)
