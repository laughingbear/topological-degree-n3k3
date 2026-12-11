"""P353: Gale-dual reading of the 2D model (open-path form of R1*).
Planar path g_0..g_{N-1} in S^2 (N = n+1 = 2k+2 points, V = 2k+3).  G = 3 x N.  Gale dual Gb = N x (N-3), columns a basis of ker G.
Claims tested here (hand derivation in the record):
 (D1) pair (i,j) crosses  <=>  0 in conv(g_{i-1},g_i,g_{j-1},g_j)  <=>  F = complement of S is a facet of the Gale cone
      (a hyperplane through Gb_F with all other Gb_r strictly on one side).
 (D2) the positive dependence alpha on S equals Gb x_F restricted to S (x_F = inner facet normal), hence
      ell_ij(h) = <x_F, y>,  y = Gb^T h in R^{N-3}: heights modulo shear = R^{N-3}, forms = inner facet normals.
 (D3) iota_ij = -sign det(g_i,g_{j-1},g_j) = eps(i,j) * chi(F, i-1) with chi = sign det Gb_{sorted(F+{i-1})} times sign(c),
      c the Gale constant: det G_T = c (-1)^{sum T} det Gb_{T^c}; eps found empirically then proved.
 (D4) a sign pattern eta on the crossing pairs is realisable  <=>  there is y with eta_F <x_F,y> > 0: a hyperplane cut of the
      facet normals.  Necessary: the + facets and the - facets are each connected in the dual graph of the Gale polytope.
"""
import itertools, numpy as np
from scipy.linalg import null_space
from scipy.optimize import linprog

def gale(g):
    G = np.asarray(g).T                     # 3 x N
    Gb = null_space(G)                      # N x (N-3)
    return G, Gb

def gale_constant(G, Gb):
    N = G.shape[1]
    for T in itertools.combinations(range(N), 3):
        dT = np.linalg.det(G[:, T]); Tc = [r for r in range(N) if r not in T]
        dc = np.linalg.det(Gb[Tc, :])
        if abs(dc) > 1e-9 and abs(dT) > 1e-9:
            return dT / ((-1) ** sum(T) * dc)
    raise ValueError

def check_gale_identity(G, Gb, c, tol=1e-7):
    N = G.shape[1]; worst = 0
    for T in itertools.combinations(range(N), 3):
        Tc = [r for r in range(N) if r not in T]
        lhs = np.linalg.det(G[:, T]); rhs = c * (-1) ** sum(T) * np.linalg.det(Gb[Tc, :])
        worst = max(worst, abs(lhs - rhs))
    return worst

def facets(Gb, tol=1e-9):
    """facets of the Gale cone: (N-3)-subsets F with inner normal x (|x|=1): <Gb_r, x> = 0 on F, > 0 off F."""
    N, m = Gb.shape; out = {}
    for F in itertools.combinations(range(N), m - 1):
        x = null_space(Gb[list(F), :])
        if x.shape[1] != 1: continue
        x = x[:, 0]; rest = [r for r in range(N) if r not in F]
        vals = Gb[rest, :] @ x
        if (vals > tol).all(): out[F] = x
        elif (vals < -tol).all(): out[F] = -x
    return out

def pairs(N):
    n = N - 1
    return [(i, j) for i in range(1, n + 1) for j in range(i + 2, n + 1)]

def S_of(i, j): return (i - 1, i, j - 1, j)
def F_of(i, j, N): return tuple(r for r in range(N) if r not in S_of(i, j))

def dependence(a, b, c, d):
    return np.array([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])

def model_pairs(g):
    """own copy of model2d.pair_table: (crossing, positive alpha, iota)."""
    N = len(g); out = {}
    for (i, j) in pairs(N):
        a, b, c, d = g[i - 1], g[i], g[j - 1], g[j]
        dep = dependence(a, b, c, d); sg = np.sign(dep)
        if (sg == sg[0]).all(): out[(i, j)] = (True, sg[0] * dep, -int(sg[0]))
        else: out[(i, j)] = (False, dep, 0)
    return out

def dual_graph(fac):
    Fs = list(fac); adj = {F: set() for F in Fs}
    for A, B in itertools.combinations(Fs, 2):
        if len(set(A) & set(B)) == len(A) - 1: adj[A].add(B); adj[B].add(A)
    return adj

def connected(nodes, adj):
    nodes = set(nodes)
    if not nodes: return True
    start = next(iter(nodes)); seen = {start}; stack = [start]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w in nodes and w not in seen: seen.add(w); stack.append(w)
    return seen == nodes

def realisable_y(normals, eta):
    """exists y with eta_F <x_F, y> >= 1 for all F?"""
    A = -np.array([e * x for x, e in zip(normals, eta)]); m = A.shape[1]
    res = linprog(np.zeros(m), A_ub=A, b_ub=-np.ones(len(A)), bounds=[(None, None)] * m, method='highs')
    return res.status == 0

def analyse(g, tol=1e-9):
    g = np.asarray(g); N = len(g)
    G, Gb = gale(g); c = gale_constant(G, Gb)
    assert check_gale_identity(G, Gb, c) < 1e-6
    fac = facets(Gb, tol); mp = model_pairs(g)
    rep = dict(N=N, nfacets=len(fac), ok_D1=True, ok_D2=True, cross=[], iota={}, chi={}, eps={}, normals={})
    for (i, j) in pairs(N):
        F = F_of(i, j, N); cross = mp[(i, j)][0]
        if cross != (F in fac): rep['ok_D1'] = False
        if cross:
            x = fac[F]; lam = Gb @ x; S = list(S_of(i, j)); al = mp[(i, j)][1]
            # lam zero off S, positive on S, proportional to alpha
            if np.abs(np.delete(lam, S)).max() > 1e-7 or (lam[S] <= 0).any(): rep['ok_D2'] = False
            ratio = lam[S] / al
            if ratio.std() / ratio.mean() > 1e-6: rep['ok_D2'] = False
            io = mp[(i, j)][2]
            rows = sorted(list(F) + [i - 1]); chi = int(np.sign(c * np.linalg.det(Gb[rows, :])))
            rep['cross'].append((i, j)); rep['iota'][(i, j)] = io; rep['chi'][(i, j)] = chi; rep['eps'][(i, j)] = io * chi
            rep['normals'][(i, j)] = x
    rep['fac'] = fac; rep['Gb'] = Gb; rep['c'] = c
    return rep
