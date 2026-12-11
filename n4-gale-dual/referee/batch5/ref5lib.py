"""Batch-5 referee library (own code, written from CLAIMS.md section 0 and record 2 section 1 only; nothing imported from the package).

Conventions (CLAIMS.md section 0):
  g : (N,3) unit rows g_0..g_{N-1}, N = 2k+2, planar geodesic path with n = N-1 arcs; arc i = (g_{i-1}, g_i).
  pair (i,j), 1 <= i, i+1 < j <= n;  S_ij = {i-1, i, j-1, j};  F_ij = complement of S_ij in {0..N-1}.
  dependence of (a,b,c,d) = (det(b,c,d), -det(a,c,d), det(a,b,d), -det(a,b,c))  (a*dep0 + b*dep1 + c*dep2 + d*dep3 = 0).
  crossing  <=> all four coefficients have one sign sigma;  alpha = sigma*dep > 0;  iota = -sigma = -sign det(g_i, g_{j-1}, g_j).
  ell_ij(h) = alpha . (h_{i-1}, h_i, h_{j-1}, h_j);  eta_ij = sign ell_ij(h).
Gale dual: G = 3 x N (columns g_l), Gb = N x (N-3) with columns a basis of ker G (own choice: SVD), rows gb_l.
"""
import itertools
import numpy as np
from scipy.optimize import linprog

# ----------------------------------------------------------------------------- paths and pairs
def unit(X):
    X = np.asarray(X, float); return X / np.linalg.norm(X, axis=-1, keepdims=True)

def rand_path(N, rng, kind='uniform', step=0.8):
    if kind == 'uniform':
        return unit(rng.standard_normal((N, 3)))
    g = [unit(rng.standard_normal(3))]
    for _ in range(N - 1):
        g.append(unit(g[-1] + step * rng.standard_normal(3)))
    return np.array(g)

def pairs(N):
    n = N - 1
    return [(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1)]

def S_of(i, j): return (i - 1, i, j - 1, j)
def F_of(i, j, N): return tuple(r for r in range(N) if r not in S_of(i, j))

def is_H_set(F, N):
    """is the label set F the complement of two disjoint dominoes? returns the pair (i,j) or None."""
    S = sorted(set(range(N)) - set(F))
    if len(S) != 4: return None
    a, b, c, d = S
    if b == a + 1 and d == c + 1 and c > b:
        return (b, d)
    return None

def dependence(a, b, c, d):
    det = np.linalg.det
    return np.array([det([b, c, d]), -det([a, c, d]), det([a, b, d]), -det([a, b, c])])

def pair_table(g):
    """(i,j) -> dict(cross, alpha (positive if crossing), iota, dep)."""
    N = len(g); out = {}
    for (i, j) in pairs(N):
        dep = dependence(g[i - 1], g[i], g[j - 1], g[j]); sg = np.sign(dep)
        if (sg == sg[0]).all():
            sigma = int(sg[0]); out[(i, j)] = dict(cross=True, alpha=sigma * dep, iota=-sigma, dep=dep)
        else:
            out[(i, j)] = dict(cross=False, alpha=None, iota=0, dep=dep)
    return out

def generic(g, tol=1e-9):
    N = len(g)
    return min(abs(np.linalg.det(g[list(T)])) for T in itertools.combinations(range(N), 3)) > tol

def min_minor(g):
    N = len(g)
    return min(abs(np.linalg.det(g[list(T)])) for T in itertools.combinations(range(N), 3))

# ----------------------------------------------------------------------------- Gale dual
def gale(g):
    G = np.asarray(g, float).T                      # 3 x N
    _, s, Vt = np.linalg.svd(G)                     # rows of Vt beyond rank span ker G
    assert s.min() > 1e-12
    Gb = Vt[3:].T                                   # N x (N-3), orthonormal columns
    assert np.abs(G @ Gb).max() < 1e-10
    return G, Gb

def gale_constant(G, Gb):
    """c in det G_T = c (-1)^{sum T} det Gb_{T^c}, from the first nonzero pair; returns (c, worst residual over all T)."""
    N = G.shape[1]; c = None; worst = 0.0
    for T in itertools.combinations(range(N), 3):
        Tc = [r for r in range(N) if r not in T]
        lhs = np.linalg.det(G[:, list(T)]); rhs0 = (-1) ** sum(T) * np.linalg.det(Gb[Tc, :])
        if c is None:
            if abs(rhs0) > 1e-9 and abs(lhs) > 1e-9: c = lhs / rhs0
            else: continue
        worst = max(worst, abs(lhs - c * rhs0))
    return c, worst

def null_vector(A):
    """unit vector spanning the 1-dim null space of A ((m-1) x m, full row rank); None otherwise."""
    _, s, Vt = np.linalg.svd(A)
    if s[-1] < 1e-9 * max(1.0, s[0]): return None     # rows dependent -> null space >= 2-dim (we need exactly 1-dim)
    return Vt[-1]

def cone_facets(Gb, tol=1e-9):
    """facets of cone(gb_0..gb_{N-1}): (N-4)-sets F with an inner normal x: <gb_r,x> = 0 on F, > 0 off F.  dict F -> x (unit)."""
    N, m = Gb.shape; out = {}
    for F in itertools.combinations(range(N), m - 1):
        x = null_vector(Gb[list(F), :])
        if x is None: continue
        rest = [r for r in range(N) if r not in F]; vals = Gb[rest, :] @ x
        if (vals > tol).all(): out[F] = x
        elif (vals < -tol).all(): out[F] = -x
    return out

def o_of(Gb, F, x):
    """o(F) = sign det(gb_{F sorted}, x_F)."""
    return int(np.sign(np.linalg.det(np.vstack([Gb[list(F), :], x[None, :]]))))

# ----------------------------------------------------------------------------- dictionary checks per path
def analyse(g, tol=1e-9, want_facets=True):
    """returns dict with: tab, G, Gb, c, fac (all cone facets), crossing pairs, D1/D2/D3 pass flags, per-pair data."""
    g = np.asarray(g, float); N = len(g)
    tab = pair_table(g); G, Gb = gale(g); c, worst = gale_constant(G, Gb)
    fac = cone_facets(Gb, tol)
    cross = [p for p in pairs(N) if tab[p]['cross']]
    rep = dict(N=N, tab=tab, G=G, Gb=Gb, c=c, identity_residual=worst, fac=fac, cross=cross,
               D1=True, D2=True, D3=True, normals={}, iota={}, o={}, lam_ratio_err=0.0)
    # D1: crossing <=> F_ij is a cone facet
    for p in pairs(N):
        F = F_of(*p, N)
        if tab[p]['cross'] != (F in fac): rep['D1'] = False
    for p in cross:
        F = F_of(*p, N)
        if F not in fac: continue
        x = fac[F]; lam = Gb @ x; S = list(S_of(*p))
        # D2: lam = Gb x_F vanishes off S, positive on S, proportional to alpha
        off = np.delete(lam, S)
        if np.abs(off).max() > 1e-7 or (lam[S] <= 0).any(): rep['D2'] = False
        ratio = lam[S] / tab[p]['alpha']
        err = ratio.std() / abs(ratio.mean()); rep['lam_ratio_err'] = max(rep['lam_ratio_err'], err)
        if err > 1e-6: rep['D2'] = False
        # D3: iota = -sign(c) * o(F)
        o = o_of(Gb, F, x); rep['o'][p] = o; rep['normals'][p] = x; rep['iota'][p] = tab[p]['iota']
        if tab[p]['iota'] != -int(np.sign(c)) * o: rep['D3'] = False
    rep['vertices_P'] = sorted(set(v for F in fac for v in F))
    return rep

def adjacent_H_pairs(rep):
    """pairs of crossing (H-)facets sharing N-5 labels, with slide type (|di|,|dj|) and iota product and the D3' parity counts."""
    N = rep['N']; out = []
    Fm = {F_of(*p, N): p for p in rep['cross']}
    for A, B in itertools.combinations(Fm, 2):
        R = set(A) & set(B)
        if len(R) != N - 5: continue
        u = (set(A) - R).pop(); u2 = (set(B) - R).pop()
        pa, pb = Fm[A], Fm[B]
        typ = (abs(pa[0] - pb[0]), abs(pa[1] - pb[1]))
        cnt_u = sum(1 for r in R if r > u); cnt_u2 = sum(1 for r in R if r > u2)
        out.append(dict(pa=pa, pb=pb, type=typ, prod=rep['iota'][pa] * rep['iota'][pb],
                        parity_equal=(cnt_u - cnt_u2) % 2 == 0, o_prod=rep['o'][pa] * rep['o'][pb]))
    return out

def link_cycles(fac, N):
    """for every label set E of size N-6 lying in >= 3 facets: the facets containing E in cyclic order (consecutive share N-5).
    Returns list of (E, [facets]).  At N = 6, E = () and the cycle is the whole polygon."""
    Fs = list(fac); out = []
    verts = sorted(set(v for F in Fs for v in F))
    for E in itertools.combinations(verts, N - 6):
        around = [F for F in Fs if set(E) <= set(F)]
        if len(around) < 3: continue
        order = [around[0]]; rest = set(around[1:])
        while rest:
            nxt = [B for B in rest if len(set(B) & set(order[-1])) == N - 5]
            if not nxt: return None
            order.append(nxt[0]); rest.remove(nxt[0])
        if len(set(order[0]) & set(order[-1])) != N - 5: return None
        out.append((E, order))
    return out

def changes_around(cycle_signs):
    s = list(cycle_signs); return sum(1 for a, b in zip(s, s[1:] + s[:1]) if a != b)

# ----------------------------------------------------------------------------- LP realisability and Phi
def realisable(normals, eta):
    """exists y with eta_F <x_F, y> >= 1 for all F (strict feasibility, scale-free)?"""
    A = -np.array([e * x for x, e in zip(normals, eta)]); m = A.shape[1]
    res = linprog(np.zeros(m), A_ub=A, b_ub=-np.ones(len(A)), bounds=[(None, None)] * m, method='highs')
    return res.status == 0

def phi_lp(rep):
    """exact Phi = max over realisable eta (on crossing pairs) of sum iota*eta; searched by number of flips from eta = iota."""
    cr = rep['cross']; U = len(cr)
    if U == 0: return 0, ()
    normals = [rep['normals'][p] for p in cr]; io = np.array([rep['iota'][p] for p in cr])
    for m in range(U + 1):
        for flip in itertools.combinations(range(U), m):
            eta = io.copy(); eta[list(flip)] *= -1
            if realisable(normals, eta): return U - 2 * m, tuple(int(e) for e in eta)
    raise RuntimeError('no realisable pattern?')

def facet_weights(rep):
    """list of facets Fs, weight w (iota on H-facets, 0 elsewhere)."""
    N = rep['N']; Fs = list(rep['fac']); idx = {F: t for t, F in enumerate(Fs)}
    w = np.zeros(len(Fs))
    for p in rep['cross']: w[idx[F_of(*p, N)]] = rep['iota'][p]
    return Fs, idx, w

def feasible_patterns(Fs, cycles, half=True):
    """all +-1 colourings of the facets (one of each +-pair if half) with <= 2 changes around every link cycle; int8 (m, f)."""
    f = len(Fs); idx = {F: t for t, F in enumerate(Fs)}
    nb = f - 1 if half else f
    pats = np.arange(1 << nb, dtype=np.int64)
    bits = ((pats[:, None] >> np.arange(f)) & 1).astype(np.int8)       # top bit 0 if half
    ok = np.ones(len(pats), bool)
    for E, cyc in cycles:
        c = [idx[F] for F in cyc]; b = bits[:, c]
        ok &= (b != np.roll(b, -1, axis=1)).sum(axis=1) <= 2
    return (2 * bits[ok] - 1).astype(np.int8)

def phi_face(rep):
    """max over 2-colourings of ALL facets of P with <= 2 changes around every (N-6)-face link of sum_H iota*eta."""
    Fs, idx, w = facet_weights(rep); cycles = link_cycles(rep['fac'], rep['N'])
    assert cycles is not None, 'link not a cycle'
    P = feasible_patterns(Fs, cycles, half=True)
    return int(np.abs(P.astype(np.int64) @ w.astype(np.int64)).max()), len(P), len(Fs), len(cycles)

def dual_adjacency(Fs):
    f = len(Fs); nb = [0] * f
    for a, b in itertools.combinations(range(f), 2):
        if len(set(Fs[a]) & set(Fs[b])) == len(Fs[a]) - 1: nb[a] |= 1 << b; nb[b] |= 1 << a
    return nb

def connected_mask(mask, nb):
    if mask == 0: return True
    start = mask & -mask; seen = start; frontier = start
    while frontier:
        new = 0; m = frontier
        while m:
            b = m & -m; m ^= b; new |= nb[b.bit_length() - 1]
        new &= mask & ~seen
        if not new: break
        seen |= new; frontier = new
    return seen == mask

def phi_conn(rep):
    """max over 2-colourings of all facets with both colour classes connected in the dual graph of sum_H iota*eta (brute force)."""
    Fs, idx, w = facet_weights(rep); f = len(Fs); nb = dual_adjacency(Fs); full = (1 << f) - 1
    wl = [int(x) for x in w]; tot = sum(wl); best = -10 ** 9
    # fix facet f-1 in the '+' class (symmetry eta -> -eta), enumerate the + class as a bitmask containing bit f-1
    for S in range(1 << (f - 1)):
        plus = S | (1 << (f - 1))
        sc = 2 * sum(wl[t] for t in range(f) if plus >> t & 1) - tot
        if abs(sc) <= best: continue
        if connected_mask(plus, nb) and connected_mask(full & ~plus, nb):
            best = max(best, abs(sc))
    return best

# ----------------------------------------------------------------------------- 4D side (own, from CLAIMS section 0)
def thmC(V):
    th = np.pi * (V + 1) / V; t = th * np.arange(V)
    return unit(np.column_stack([np.cos(t), np.sin(t), np.cos(3 * t), np.sin(3 * t)]))

def planar_data(C, v):
    """project Gamma minus C_v along M = C_v: g_l = unit projection of C_{v+1+l} onto M^perp, in an orthonormal frame B (3x4)
    with det[B; M] = +1; heights h_l = <C_{v+1+l}, M> / |projection|."""
    C = np.asarray(C, float); V = len(C); M = C[v]
    B = np.linalg.svd(M[None, :])[2][1:].copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    order = [(v + 1 + l) % V for l in range(V - 1)]; P = C[order]
    Gp = P @ B.T; nG = np.linalg.norm(Gp, axis=1)
    return Gp / nG[:, None], (P @ M) / nG

def x_v_4d(C, v):
    """x_v = sum over facets t = (a,a+1,c,c+1) not containing v of s_t [ +-C_v in open cone(C_t) ]  (own, from CLAIMS section 0)."""
    C = np.asarray(C, float); V = len(C); x = 0; U = 0
    for a in range(V):
        for c in range(a + 2, V):
            if a == 0 and c == V - 1: continue
            t = (a, (a + 1) % V, c, (c + 1) % V)
            if v in t: continue
            Mt = C[list(t)]; s = int(np.sign(np.linalg.det(Mt)))
            lam = np.linalg.solve(Mt.T, C[v])
            if (lam > 0).all() or (lam < 0).all(): x += s; U += 1
    return x, U
