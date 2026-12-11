"""Referee library (own conventions) for the C(V,4) -> S^3 vertex-map degree problem.
Everything here was written independently of the package's code; conventions are fixed below and
tested against invariance checks rather than copied.

Conventions:
  * vertices C_0..C_{V-1}: rows of a (V,4) array, unit vectors in R^4.
  * facets of C(V,4): Gale evenness for d=4 -> {i,i+1,j,j+1} (cyclic), two disjoint edges of the V-cycle.
    Ordered tuple (i, i+1, j, j+1) with i<j, j+1 taken mod V; (i,j)=(0,V-1) excluded (same as {V-1,0,...} dup).
  * facet sign s_t = sign det(C_i, C_{i+1}, C_j, C_{j+1}) in that order.  Coherence of this orientation is
    TESTED (deg(u) independent of u), not assumed.
  * deg(u) = sum_t s_t [u in cone(C_t)], cone membership by solving C_t^T lam = u, lam > 0.
  * rows: row e=(i,i+1) has columns t_k = (i,i+1,i+2+k,i+3+k), k=0..V-4 (path order).
"""
import numpy as np, itertools

def facets(V):
    F = []
    for i in range(V):
        for j in range(i + 2, V):
            if i == 0 and j == V - 1: continue
            F.append((i, i + 1, j, (j + 1) % V))
    assert len(F) == V * (V - 3) // 2
    return F

def rows(V):
    """row i -> list of facet tuples (i,i+1,i+2+k,i+3+k) in path order (as ordered tuples in canonical form)."""
    R = []
    for i in range(V):
        R.append([canon_facet(V, (i, (i + 1) % V, (i + 2 + k) % V, (i + 3 + k) % V)) for k in range(V - 3)])
    return R

def canon_facet(V, t):
    """return the canonical ordered facet tuple with the same vertex set as t."""
    S = frozenset(t)
    for f in _FAC_CACHE.setdefault(V, facets(V)):
        if frozenset(f) == S: return f
    raise ValueError(t)
_FAC_CACHE = {}

def facet_index(V):
    return {frozenset(f): k for k, f in enumerate(facets(V))}

def signs(C):
    V = len(C)
    return np.array([np.sign(np.linalg.det(C[list(t)])) for t in facets(V)], dtype=int)

def in_cone(C, t, U):
    """boolean array: U[k] in open cone(C_t)?  U shape (N,4)."""
    M = C[list(t)]            # 4x4, rows = generators
    lam = np.linalg.solve(M.T, U.T).T   # U = lam @ M
    return (lam > 0).all(axis=1)

def deg_at(C, u):
    V = len(C); s = signs(C); tot = 0
    for k, t in enumerate(facets(V)):
        if in_cone(C, t, u[None])[0]: tot += s[k]
    return int(tot)

def degree(C, trials=6, rng=None):
    """degree, with coherence check: must be the same at several random u."""
    rng = rng or np.random.default_rng(12345)
    vals = {deg_at(C, rng.standard_normal(4)) for _ in range(trials)}
    assert len(vals) == 1, f"orientation incoherent? deg values {vals}"
    return vals.pop()

def mu_all(C, U):
    """Monte-Carlo cone measures of all facets with a common sample U (N,4). Returns array over facets."""
    V = len(C)
    return np.array([in_cone(C, t, U).mean() for t in facets(V)])

def thmC(V):
    """Theorem C map (same formula the package uses; trigonometric moment-curve-like zigzag)."""
    x = np.pi * np.arange(V) / V
    return np.column_stack([np.cos(x), np.sin(x), np.cos(3 * x), np.sin(3 * x)]) * ((-1.0) ** np.arange(V))[:, None]

def unit(C):
    return C / np.linalg.norm(C, axis=1)[:, None]

# ---- triangles / hyperplanes / W_n lookup -------------------------------------------------------
def triangles(V):
    """distinct 3-subsets appearing as faces of facets, sorted; returns list of sorted tuples and index."""
    T = sorted({tuple(sorted(tr)) for t in facets(V) for tr in itertools.combinations(t, 3)})
    return T, {tr: k for k, tr in enumerate(T)}

def hyperplane_normals(C):
    """unit normal of each triangle's hyperplane (null vector of the 3x4 matrix)."""
    V = len(C); T, _ = triangles(V)
    N = []
    for tr in T:
        _, _, Vt = np.linalg.svd(C[list(tr)]); N.append(Vt[-1])
    return np.array(N)

def face_data(C):
    """for each facet: the 4 face-triangle indices and the sign of the opposite vertex against each face normal."""
    V = len(C); T, tid = triangles(V); Nrm = hyperplane_normals(C)
    FACE = []; PAT = []
    for t in facets(V):
        fi = []; pi = []
        for m in t:
            tr = tuple(sorted(set(t) - {m})); k = tid[tr]; fi.append(k); pi.append(int(np.sign(C[m] @ Nrm[k])))
        FACE.append(fi); PAT.append(pi)
    return Nrm, np.array(FACE), np.array(PAT)

def W_from_signs(sg, FACE, PAT):
    """sg: (K, m) array of +-1 signs of directions against the hyperplanes. Returns (K, F) bool: facet in W_n."""
    fs = sg[:, FACE]
    return (fs == PAT[None]).all(2) | (fs == -PAT[None]).all(2)

def W_direct(C, n):
    """direct test t in W_n: n in cone(t) or -n in cone(t)."""
    V = len(C)
    return np.array([in_cone(C, t, n[None])[0] or in_cone(C, t, -n[None])[0] for t in facets(V)])

def row_counts(C, Wrow_bool, s, V):
    """helper: not used."""
    pass

class RowStructure:
    """row/column index structure and the three direction counts N (as in the package), N_corr (with the
    odd-V offset-1 leftover correction), N' (free matching)."""
    def __init__(self, V):
        self.V = V; self.F = facets(V); fi = facet_index(V)
        self.ROWS = [[fi[frozenset(t)] for t in r] for r in rows(V)]
        self.h = (V - 3 + 1) // 2        # ceil((V-3)/2)
    def counts(self, W, pos):
        """W: (K,F) bool membership in W_n; pos: (F,) bool positive facets. Returns N_pkg, N_corr, N_prime (K,) ints."""
        V = self.V; K = W.shape[0]; WP = W & pos[None]
        Npkg = np.zeros(K, int); Ncor = np.zeros(K, int); Npr = np.zeros(K, int)
        ncol = V - 3
        for r in self.ROWS:
            cols = WP[:, r]                                   # (K, ncol) positive-and-in-W
            s0 = sum(cols[:, k] & cols[:, k + 1] for k in range(0, ncol - 1, 2))
            s1 = sum(cols[:, k] & cols[:, k + 1] for k in range(1, ncol - 1, 2))
            s0 = np.asarray(s0, int); s1 = np.asarray(s1, int)
            Npkg += np.minimum(s0, s1)
            if ncol % 2 == 0:   # odd V: offset 1 leaves columns 0 and ncol-1 unpaired (each < 1/2): +1 unit
                Ncor += np.minimum(s0, s1 + 1)
            else:               # even V: each offset leaves one column, bounded by 1/2 -> V/8 term
                Ncor += np.minimum(s0, s1)
            Npr += np.maximum(0, cols.sum(1) - self.h)
        return Npkg, Ncor, Npr
