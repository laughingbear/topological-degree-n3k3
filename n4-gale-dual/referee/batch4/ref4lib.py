"""Batch-4 referee library (own code, written from CLAIMS.md section 0 only).

Conventions:
  C : (V,4) array of unit rows C_0..C_{V-1}, indices mod V.
  facets of dC(V,4): unordered pairs of disjoint edges {(a,a+1),(c,c+1)}; stored (a,a+1,c,c+1 mod V), a<c.
  s_t = sign det(C_a, C_{a+1}, C_c, C_{c+1}).  (Swapping the two edges is an even permutation.)
  u in cone(C_t)  <=>  u = sum_m lam_m C_m with all lam_m > 0 (open cone).
  deg(u) = sum_t s_t [u in cone(C_t)]  (Theorem L: independent of generic u; TESTED, never assumed).
  NO orientation convention is applied inside this library: every quantity is returned in the orientation of the
  given C ("raw").  The callers flip C (negate one coordinate) when they want deg >= 0.
  x_v = sum_{t not containing v} s_t [ +C_v in cone(C_t) or -C_v in cone(C_t) ]   (fixP - fixQ)
  fixplus(v) = sum_{t not containing v} s_t [ +C_v in cone ],  fixminus(v) similarly with -C_v.
  w_v = sum_{t containing v} s_t [ delta in cone(proj_{C_v^perp} C_{t minus v}) ], delta generic in C_v^perp
        (link degree; this is the quantity for which L1 x_v + w_v = 2 deg holds; TESTED).
  q  = number of facets whose sign is opposite to sign(deg)  (q = #negative facets when deg > 0).
  Fan of Gamma' = Gamma minus v: the 2k-1 facets (v-1, v+1, j, j+1) of C(V-1,4), j = v+2 .. v-3 (mod V);
        fan sign s_j = sign det(C_{v-1}, C_{v+1}, C_j, C_{j+1});  deg_B(M) = sum_fan s_j [M in cone].
  M_1(v) = sum_{t not containing v} s_t [C_v has exactly one negative coordinate in basis C_t].
  n_kappa(u) = sum_t s_t [u has exactly kappa negative coordinates in basis C_t];  X := n_1.
"""
import numpy as np
from fractions import Fraction

_FA = {}
def facets(V):
    """array (F,4) of facets (a,a+1,c,c+1 mod V), a<c, edges disjoint. F = V(V-3)/2."""
    if V not in _FA:
        out = []
        for a in range(V):
            for c in range(a + 2, V):
                if a == 0 and c == V - 1:
                    continue
                out.append((a, a + 1, c, (c + 1) % V))
        assert len(out) == V * (V - 3) // 2
        _FA[V] = np.array(out)
    return _FA[V]

def unit(C):
    C = np.asarray(C, float)
    return C / np.linalg.norm(C, axis=1)[:, None]

def thmC(V):
    t = np.pi * np.arange(V) / V
    return unit(np.column_stack([np.cos(t), np.sin(t), np.cos(3 * t), np.sin(3 * t)]) * ((-1.0) ** np.arange(V))[:, None])

def kD(V):
    k = (V - 3) // 2
    return k, k * (k + 1) // 2

def reflect(C):
    """reverse the orientation of R^4 (negate the last coordinate)."""
    C = np.array(C, float).copy(); C[:, 3] *= -1; return C

# ---------- basic signs and coordinates ----------
def signs_and_inv(C):
    V = len(C); FA = facets(V); M = C[FA]                 # (F,4,4) rows = generators
    det = np.linalg.det(M)
    s = np.sign(det).astype(int)
    Minv = np.linalg.inv(np.transpose(M, (0, 2, 1)))       # solves M^T lam = u
    return s, Minv, det

def coords(Minv, U):
    """(F,N,4) coordinates lam of each u in U (N,4) in each facet basis."""
    return np.einsum('fij,nj->fni', Minv, np.atleast_2d(U))

MARGIN = 1e-10

def deg_raw(C, ntry=4, seed=12345, margin=MARGIN):
    """deg(u) at ntry random generic u; returns the common value or raises if incoherent."""
    rng = np.random.default_rng(seed)
    s, Minv, det = signs_and_inv(C)
    if np.abs(det).min() < 1e-13:
        raise ValueError('degenerate facet')
    U = unit(rng.standard_normal((ntry, 4)))
    L = coords(Minv, U)
    if np.abs(L).min() < margin:
        raise ValueError('direction too close to a cone boundary')
    d = (s[:, None] * (L > 0).all(2)).sum(0)
    if not (d == d[0]).all():
        raise ValueError(f'incoherent degree {d}')
    return int(d[0])

def nkappa_raw(C, u, s=None, Minv=None):
    """(n_0,...,n_4) at direction u (signed counts by number of negative coordinates)."""
    if s is None:
        s, Minv, _ = signs_and_inv(C)
    L = coords(Minv, u[None])[:, 0, :]
    assert np.abs(L).min() > MARGIN
    kap = (L < 0).sum(1)
    return np.array([int((s * (kap == m)).sum()) for m in range(5)])

def vertex_raw(C, v, s=None, Minv=None):
    """dict: fixplus, fixminus, x, M1 (facets not containing v), q_v (negative facets containing v), nfac_v."""
    V = len(C); FA = facets(V)
    if s is None:
        s, Minv, _ = signs_and_inv(C)
    L = coords(Minv, C[v][None])[:, 0, :]
    notv = ~(FA == v).any(1)
    assert np.abs(L[notv]).min() > MARGIN, 'C_v on a cone boundary'
    plus = notv & (L > 0).all(1); minus = notv & (L < 0).all(1)
    kap = (L < 0).sum(1)
    one = notv & (kap == 1)
    return dict(fixplus=int((s * plus).sum()), fixminus=int((s * minus).sum()),
                x=int((s * (plus | minus)).sum()), M1=int((s * one).sum()),
                fixP=int(((plus | minus) & (s > 0)).sum()), fixQ=int(((plus | minus) & (s < 0)).sum()),
                U=int((plus | minus).sum()),
                qv=int(((~notv) & (s < 0)).sum()), nfac_v=int((~notv).sum()))

def perp_basis(u):
    return np.linalg.svd(u[None])[2][1:]                      # (3,4)

def link_degree_raw(C, v, s=None, ntry=3, seed=777):
    """w_v: sum over facets containing v of s_t [delta in cone(projected C_{t minus v})], several generic delta."""
    V = len(C); FA = facets(V)
    if s is None:
        s = signs_and_inv(C)[0]
    rng = np.random.default_rng(seed + 1000 * v)
    u = C[v]; B = perp_basis(u)
    idx = np.where((FA == v).any(1))[0]
    P = []
    for t in FA[idx]:
        others = [m for m in t if m != v]
        P.append(C[others] @ B.T)                             # (3,3): rows = projected generators
    P = np.array(P)                                           # (n,3,3)
    Pinv = np.linalg.inv(np.transpose(P, (0, 2, 1)))
    vals = set()
    for _ in range(ntry):
        delta = rng.standard_normal(3)
        lam = np.einsum('fij,j->fi', Pinv, delta)
        assert np.abs(lam).min() > MARGIN
        vals.add(int((s[idx] * (lam > 0).all(1)).sum()))
    assert len(vals) == 1, f'link degree incoherent {vals}'
    return vals.pop()

def fan_raw(C, v, M=None):
    """(deg_B(M), deg_B(-M)) over the fan (v-1, v+1, j, j+1), j = v+2..v-3 mod V, M default C_v. Raw orientation."""
    V = len(C); M = C[v] if M is None else M
    a, b = (v - 1) % V, (v + 1) % V
    dp = dm = 0; n = 0
    for step in range(2, V - 2):                               # j = v+2 .. v-3  (V-4 = 2k-1 facets)
        j = (v + step) % V; j1 = (j + 1) % V
        B = C[[a, b, j, j1]]
        st = int(np.sign(np.linalg.det(B)))
        lam = np.linalg.solve(B.T, M)
        assert np.abs(lam).min() > MARGIN
        if (lam > 0).all(): dp += st
        elif (lam < 0).all(): dm += st
        n += 1
    assert n == V - 4
    return dp, dm

def delete_vertex(C, v):
    """Gamma' = Gamma minus v, relabelled v+1 -> 0, ..., v-1 -> V-2."""
    V = len(C); order = [(v + 1 + i) % V for i in range(V - 1)]
    return C[order]

def q_of(C, d=None):
    s = signs_and_inv(C)[0]
    if d is None: d = deg_raw(C)
    sg = 1 if d >= 0 else -1
    return int((s == -sg).sum())

def orient(C):
    """C with deg >= 0 (reflect if needed); returns (C, deg)."""
    d = deg_raw(C)
    if d < 0:
        C = reflect(C); d = -d
    return C, d

def full_profile(C):
    """deg>=0 orientation: deg, q, x[v], w[v], fixplus, fixminus, M1, qv, fan (dBp, dBm), y, deg(Gamma minus v)."""
    C, d = orient(C)
    V = len(C); s, Minv, _ = signs_and_inv(C)
    q = int((s < 0).sum())
    rows = []
    for v in range(V):
        vr = vertex_raw(C, v, s, Minv)
        w = link_degree_raw(C, v, s)
        dp, dm = fan_raw(C, v)
        Cp = delete_vertex(C, v)
        dprime = deg_raw(Cp)
        vr.update(w=w, dBp=dp, dBm=dm, y=dp + dm, degp=dprime, v=v)
        rows.append(vr)
    return dict(C=C, V=V, deg=d, q=q, rows=rows)

# ---------- rows / N' / fx (batch-3 quantities, own implementation) ----------
def row_lists(V):
    """rows[a] = facet indices of row (a,a+1) in column order k = 0..V-4 (columns (a+2+k, a+3+k))."""
    FA = facets(V); fi = {frozenset(t): i for i, t in enumerate(FA)}
    return [[fi[frozenset({a, (a + 1) % V, (a + 2 + k) % V, (a + 3 + k) % V})] for k in range(V - 3)] for a in range(V)]

def Nprime(C, U, s=None, Minv=None):
    """N'(n) = sum_e max(0, W_e^+(n) - h), W_e^+ = # positive facets of row e with +-n in cone; h = ceil((V-3)/2)."""
    V = len(C); h = (V - 2) // 2
    if s is None: s, Minv, _ = signs_and_inv(C)
    L = coords(Minv, U)                                        # (F,N,4)
    W = (L > 0).all(2) | (L < 0).all(2)
    WP = (W & (s > 0)[:, None]).astype(int)
    R = np.array(row_lists(V))
    cnt = WP[R].sum(1)                                         # (V,N)
    return np.maximum(cnt - h, 0).sum(0), np.abs(L).min()

def fx(C, v, s=None, Minv=None):
    """fx(v) = sum_e (W_e^{fix,+}(v) - h)^+ ; W_e^{fix,+}(v) = # positive facets t in row e, v not in t, +-C_v in cone."""
    V = len(C); h = (V - 2) // 2; FA = facets(V)
    if s is None: s, Minv, _ = signs_and_inv(C)
    L = coords(Minv, C[v][None])[:, 0, :]
    notv = ~(FA == v).any(1)
    W = notv & ((L > 0).all(1) | (L < 0).all(1)) & (s > 0)
    R = np.array(row_lists(V))
    cnt = W.astype(int)[R].sum(1)
    return int(np.maximum(cnt - h, 0).sum()), cnt

# ---------- exact rational re-check of signs for one map ----------
def _det4(M):
    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    tot = Fraction(0)
    for j in range(4):
        minor = [[M[i][c] for c in range(4) if c != j] for i in range(1, 4)]
        tot += (-1) ** j * M[0][j] * det3(minor)
    return tot

def exact_vertex(C, v):
    """x_v, fixP, fixQ, U in exact rational arithmetic on the float coordinates read as exact dyadics."""
    V = len(C); FA = facets(V)
    Cf = [[Fraction(float(x)) for x in row] for row in C]
    n = Cf[v]
    x = P = Q = 0; minmargin = None
    for t in FA:
        if v in t: continue
        M = [Cf[m] for m in t]; D = _det4(M); assert D != 0
        lam = []
        for m in range(4):
            Mm = [r[:] for r in M]; Mm[m] = n; lam.append(_det4(Mm) / D)
        assert all(l != 0 for l in lam)
        mg = min(abs(l) for l in lam); minmargin = mg if minmargin is None else min(minmargin, mg)
        st = 1 if D > 0 else -1
        if all(l > 0 for l in lam) or all(l < 0 for l in lam):
            x += st; P += (st > 0); Q += (st < 0)
    return x, P, Q, float(minmargin)

def exact_deg(C, u):
    V = len(C); FA = facets(V)
    Cf = [[Fraction(float(x)) for x in row] for row in C]; uf = [Fraction(float(x)) for x in u]
    d = 0
    for t in FA:
        M = [Cf[m] for m in t]; D = _det4(M); assert D != 0
        lam = []
        for m in range(4):
            Mm = [r[:] for r in M]; Mm[m] = uf; lam.append(_det4(Mm) / D)
        assert all(l != 0 for l in lam)
        if all(l > 0 for l in lam): d += 1 if D > 0 else -1
    return d
