"""Referee (batch 3) independent library.  Written from the definitions in CLAIMS.md / A-prime record §0 only.
Conventions (own):
  * C: (V,4) array of unit rows, C_0..C_{V-1}, indices mod V.
  * facets = unordered pairs of DISJOINT edges {(a,a+1),(c,c+1)} of the V-cycle; stored as the ordered tuple
    (a, a+1, c, c+1 mod V) with a < c (both edges in cyclic direction).  F = V(V-3)/2.
  * s_t = sign det(C_a, C_{a+1}, C_c, C_{c+1}).  Swapping the two edges is an even permutation, so the sign does not
    depend on which edge is written first.  Coherence (deg(u) independent of u) is TESTED, never assumed.
  * cone test: u in cone(C_t)  <=>  solve  u = sum lam_m C_m  with all lam_m > 0.
  * row e=(a,a+1): columns f_k = (a+2+k, a+3+k), k = 0..V-4 (path order), h = ceil((V-3)/2).
  * N'(n) = sum_e max(0, W_e^+(n) - h),  W_e^+(n) = # positive facets of row e with n or -n in their cone.
"""
import numpy as np, itertools

_FC = {}
def facets(V):
    if V in _FC: return _FC[V]
    out = []
    for a in range(V):
        for c in range(a + 2, V):
            if a == 0 and c == V - 1: continue          # edges (0,1) and (V-1,0) share vertex 0
            out.append((a, a + 1, c, (c + 1) % V))
    assert len(out) == V * (V - 3) // 2
    _FC[V] = out
    return out

def facet_array(V): return np.array(facets(V))

_FI = {}
def facet_index(V):
    if V not in _FI: _FI[V] = {frozenset(t): i for i, t in enumerate(facets(V))}
    return _FI[V]

_RW = {}
def rows(V):
    """rows[a] = list of facet indices of row (a,a+1) in column-path order k=0..V-4."""
    if V in _RW: return _RW[V]
    fi = facet_index(V); R = []
    for a in range(V):
        R.append([fi[frozenset({a, (a + 1) % V, (a + 2 + k) % V, (a + 3 + k) % V})] for k in range(V - 3)])
    _RW[V] = R
    return R

def row_of_facet(V):
    """(F,2) array: the two rows (edges) of each facet, [a, c]."""
    return facet_array(V)[:, [0, 2]]

def h_of(V): return (V - 3 + 1) // 2

def unit(C):
    C = np.asarray(C, float); return C / np.linalg.norm(C, axis=1)[:, None]

def gens(C):
    """(F,4,4) generator matrices, rows = generators in facet tuple order."""
    return C[facet_array(len(C))]

def signs(C):
    return np.sign(np.linalg.det(gens(C))).astype(int)

def lam_all(C, U):
    """barycentric-type coefficients: for every facet t and every direction u in U (N,4), lam with u = sum lam_m C_m.
    returns (F, N, 4)."""
    M = gens(C)                                            # (F,4,4)
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))       # solves M^T lam = u
    U = np.atleast_2d(U)
    return np.einsum('fij,nj->fni', Minv, U)

def in_cone(C, U):
    """(F,N) bool: U[n] in open cone(C_t)."""
    return (lam_all(C, U) > 0).all(2)

def deg_at(C, u):
    return int((signs(C) * in_cone(C, u[None])[:, 0]).sum())

def degree(C, trials=8, seed=7):
    rng = np.random.default_rng(seed)
    vals = {deg_at(C, rng.standard_normal(4)) for _ in range(trials)}
    assert len(vals) == 1, f"incoherent orientation {vals}"
    return vals.pop()

def orient(C):
    """unit rows, oriented so deg > 0 (negate one coordinate if needed)."""
    C = unit(C)
    if degree(C) < 0:
        C = C.copy(); C[:, 0] *= -1
    return C

def W_mask(C, U):
    """(F,N) bool: facet t in W_n (n or -n in cone)."""
    L = lam_all(C, U)
    return (L > 0).all(2) | (L < 0).all(2)

def row_pos_counts(C, W, s=None):
    """W: (F,N) bool.  returns (V,N) int: W_e^+(n) for every row e."""
    V = len(C); s = signs(C) if s is None else s
    WP = (W & (s > 0)[:, None]).astype(int)
    R = np.array(rows(V))                                  # (V, V-3)
    return WP[R].sum(1)

def Nprime(C, U, s=None):
    V = len(C); h = h_of(V)
    cnt = row_pos_counts(C, W_mask(C, U), s)
    return np.maximum(cnt - h, 0).sum(0)

def mc_mu(C, N=200000, seed=0):
    """Monte-Carlo normalised solid angles of all facet cones."""
    rng = np.random.default_rng(seed); U = unit(rng.standard_normal((N, 4)))
    return in_cone(C, U).mean(1)

# ---------------- Theorem C (inherited explicit same-sign extremal map) ----------------
def thmC(V):
    x = np.pi * np.arange(V) / V
    return np.column_stack([np.cos(x), np.sin(x), np.cos(3 * x), np.sin(3 * x)]) * ((-1.0) ** np.arange(V))[:, None]

def D_of(V):
    b = (V - 3) // 2; return b * (b + 1) // 2

# ---------------- vertex quantities ----------------
def fixed_part(C, v):
    """For vertex v: dict with boolean arrays over facets: plus (= +C_v in cone t, t not containing v),
    minus (= -C_v in cone t, t not containing v); plus sign array."""
    V = len(C); FA = facet_array(V); s = signs(C)
    L = lam_all(C, C[v][None])[:, 0, :]                    # (F,4)
    notv = ~(FA == v).any(1)
    plus = notv & (L > 0).all(1)
    minus = notv & (L < 0).all(1)
    return plus, minus, s

def vertex_stats(C, v):
    V = len(C); h = h_of(V)
    plus, minus, s = fixed_part(C, v)
    fixed = plus | minus
    Pp = int((plus & (s > 0)).sum()); Qp = int((plus & (s < 0)).sum())
    Pm = int((minus & (s > 0)).sum()); Qm = int((minus & (s < 0)).sum())
    R = np.array(rows(V))
    WfixP = ((fixed & (s > 0)).astype(int))[R].sum(1)       # per row
    fx = int(np.maximum(WfixP - h, 0).sum())
    deficit = int(np.maximum(h - WfixP, 0)[[a for a in range(V) if a != v and (a + 1) % V != v]].sum())
    sig_m = (s * minus.astype(int))[R].sum(1)               # sigma^-_e(v) per row
    sig_p = (s * plus.astype(int))[R].sum(1)
    return dict(Pp=Pp, Qp=Qp, Pm=Pm, Qm=Qm, fixP=Pp + Pm, fixQ=Qp + Qm, fx=fx, WfixP=WfixP,
                deficit=deficit, sig_m=sig_m, sig_p=sig_p)

def perp_basis(u):
    """(3,4) orthonormal basis of u^perp."""
    return np.linalg.svd(u[None])[2][1:]

def link_degree(C, v, delta3=None, rng=None):
    """w_v = sum_{t ni v} s_t [delta in cone(proj_{C_v^perp} C_{t minus v})], delta generic in C_v^perp (given in the
    3-dim coordinates of perp_basis(C_v))."""
    V = len(C); FA = facet_array(V); s = signs(C); u = C[v]; B = perp_basis(u)
    if delta3 is None:
        rng = rng or np.random.default_rng(11); delta3 = rng.standard_normal(3)
    tot = 0
    for t, st in zip(FA, s):
        if v not in t: continue
        others = [m for m in t if m != v]
        P3 = C[others] @ B.T                                # (3,3) rows = projected generators
        lam = np.linalg.solve(P3.T, delta3)
        if (lam > 0).all(): tot += int(st)
    return tot

def crossing_count(C, v):
    """Lemma 2 formula: signed crossings of the projected path p_{v+2} -> ... -> p_{v-2} with the arc J antipodal to
    the short arc between A = p_{v-1} and B = p_{v+1} on the great circle G = span(A,B) of S^2 = unit(C_v^perp).
    Sign: +1 if the edge crosses from the negative to the positive side of n_G = A x B."""
    V = len(C); u = C[v]; B3 = perp_basis(u)
    p = unit((C @ B3.T))                                   # projections of all vertices (row v is ~0: unused)
    A = p[(v - 1) % V]; Bp = p[(v + 1) % V]
    nG = np.cross(A, Bp); nG /= np.linalg.norm(nG)
    path = [p[(v + 2 + i) % V] for i in range(V - 3)]      # p_{v+2}..p_{v-2}: V-3 points, V-4 edges
    cnt = 0; dirs = []
    for x, y in zip(path[:-1], path[1:]):
        hx, hy = x @ nG, y @ nG
        if hx * hy >= 0: continue
        z = unit((abs(hy) * x + abs(hx) * y)[None])[0]     # crossing point on G
        ab = np.linalg.lstsq(np.stack([-A, -Bp], 1), z, rcond=None)[0]
        d = 1 if hy > 0 else -1
        dirs.append(d)
        if (ab > 0).all(): cnt += d
    return cnt, dirs

def position_in_row(V, a, v):
    """position i of vertex v in the column path c_0 = a+2, ..., c_{V-3} = a-1 of row (a,a+1); None if v in the row."""
    if v == a or v == (a + 1) % V: return None
    return (v - a - 2) % V

def random_map(V, rng):
    return unit(rng.standard_normal((V, 4)))
