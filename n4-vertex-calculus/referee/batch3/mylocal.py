"""Own prober for min N' over the cells of the arrangement adjacent to a ray rho (vertex C_v, edge midpoint, ...).
Near n = rho + eps*delta (delta in rho^perp) only the arrangement hyperplanes THROUGH rho vary; their traces on the unit
2-sphere of rho^perp are great circles, and the cells adjacent to rho are the faces of that circle arrangement.  Every face
of an arrangement of >= 2 distinct great circles is a spherical polygon; at each arrangement vertex p I compute the circles
through p, sort their tangent directions and probe the MIDPOINT of every sector (not 16 fixed directions), so every face
incident to p is visited; plus random directions.  N' is evaluated with mylib (own code) at n = rho + eps*delta.
Also: exact rational verification of a witness direction (sign of every Cramer determinant in integer arithmetic)."""
import sys, itertools, numpy as np
from fractions import Fraction
sys.path.insert(0, '/home/claude/ref'); from mylib import *

def triangle_normals(C):
    V = len(C); tris = sorted({tuple(sorted(tr)) for t in facets(V) for tr in itertools.combinations(t, 3)})
    N = []
    for tr in tris:
        _, _, Vt = np.linalg.svd(C[list(tr)]); N.append(Vt[-1])
    return tris, np.array(N)

def local_min(C, rho, Nrm=None, eps=1e-7, rad=1e-5, nrand=300, seed=0, tol=1e-9, return_dirs=False):
    V = len(C); s = signs(C)
    if Nrm is None: _, Nrm = triangle_normals(C)
    rho = rho / np.linalg.norm(rho); B = perp_basis(rho)                      # (3,4)
    thr = np.abs(Nrm @ rho) < tol
    G = Nrm[thr] @ B.T; G = G / np.linalg.norm(G, axis=1)[:, None]            # circle normals in rho^perp coords
    probes = []
    rng = np.random.default_rng(seed)
    if len(G) >= 2:
        pts = []
        for i, j in itertools.combinations(range(len(G)), 2):
            c = np.cross(G[i], G[j]); nc = np.linalg.norm(c)
            if nc > 1e-10: pts += [c / nc, -c / nc]
        pts = np.unique(np.round(np.array(pts), 9), axis=0)
        for p in pts:
            p = p / np.linalg.norm(p)
            thru = [g for g in G if abs(g @ p) < 1e-7]                        # circles through p
            # tangent directions of each circle at p: +- (g x p); collect angles in the tangent plane
            e1 = np.cross(p, thru[0]); e1 /= np.linalg.norm(e1); e2 = np.cross(p, e1)
            angs = []
            for g in thru:
                t = np.cross(g, p); t /= np.linalg.norm(t)
                a = np.arctan2(t @ e2, t @ e1); angs += [a % (2 * np.pi), (a + np.pi) % (2 * np.pi)]
            angs = np.sort(np.array(angs))
            mids = (angs + np.roll(angs, -1)) / 2; mids[-1] = (angs[-1] + angs[0] + 2 * np.pi) / 2
            for a in mids:
                d = np.cos(a) * e1 + np.sin(a) * e2
                probes.append(p + rad * d)
    probes.append(rng.standard_normal(3)) if not probes else None
    probes = np.vstack([np.array(probes), rng.standard_normal((nrand, 3))])
    probes /= np.linalg.norm(probes, axis=1)[:, None]
    U = unit(rho[None] + eps * (probes @ B))
    vals = Nprime(C, U, s)
    if return_dirs: return int(vals.min()), U[np.argmin(vals)], len(G), len(probes)
    return int(vals.min())

# ---------------- exact witness verification ----------------
def _fr(C):
    return [[Fraction(float(x)) for x in row] for row in C]

def det4_frac(M):
    # Laplace expansion, exact
    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    tot = Fraction(0)
    for j in range(4):
        minor = [[M[i][c] for c in range(4) if c != j] for i in range(1, 4)]
        tot += (-1) ** j * M[0][j] * det3(minor)
    return tot

def exact_Nprime(C, n):
    """N'(n) with every sign decided in exact rational arithmetic on the float coordinates (read as exact dyadics).
    Returns (N', |W|, |W cap P|, |W cap Q|, min nonzero |relative coefficient| encountered)."""
    V = len(C); Cf = _fr(C); nf = [Fraction(float(x)) for x in n]; FA = facets(V); h = h_of(V)
    W = []; S = []; margin = None
    for t in FA:
        M = [Cf[m] for m in t]; D = det4_frac(M)
        assert D != 0
        # Cramer: lam_m = det(M with row m replaced by n) / D
        lam = []
        for m in range(4):
            Mm = [row[:] for row in M]; Mm[m] = nf; lam.append(det4_frac(Mm) / D)
        assert all(l != 0 for l in lam), "direction on a hyperplane: not generic"
        W.append(all(l > 0 for l in lam) or all(l < 0 for l in lam)); S.append(1 if D > 0 else -1)
        mg = min(abs(l) for l in lam)
        margin = mg if margin is None else min(margin, mg)
    W = np.array(W); S = np.array(S)
    cnt = row_pos_counts(C, W[:, None], S)[:, 0]
    Np = int(np.maximum(cnt - h, 0).sum())
    return Np, int(W.sum()), int((W & (S > 0)).sum()), int((W & (S < 0)).sum()), float(margin)
