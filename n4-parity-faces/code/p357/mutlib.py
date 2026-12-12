"""P357 library: realisable mutation walks (Streltsova-Wagner sense) for the open-path form of R1*.
Path g_0..g_{N-1} in R^3 (N = 2k+2, V = 2k+3).  Pair (i,j), 1 <= i, i+2 <= j <= N-1, S = (i-1,i,j-1,j): crossing iff the dependence
alpha on S has one sign; iota = -sign det(g_i,g_{j-1},g_j) (= -sign of alpha's common sign, batch-4 register item 6).
Form ell_S(h) = sum_{a in S} alpha_a h_a (alpha positive-normalised).  Phi_LP = max over h in R^N of sum_crossing iota * sign ell_S(h)
(exact: branch and bound over sign patterns, each node an LP  eta_S ell_S(h) >= 1).  Positive rescaling of any g_l does not change Phi.
Mutation: a triple (a,b,c) with det(g_a,g_b,g_c) = 0.  Along g(t) = (1-t) gA + t gB each triple det is a cubic in t (roots exact)."""
import itertools, numpy as np
from scipy.optimize import linprog
TRIPLES = {}
def unit(X): X = np.asarray(X, float); return X / np.linalg.norm(X, axis=-1, keepdims=True)
def pairs(N): return [(i, j) for i in range(1, N) for j in range(i + 2, N)]
def thmC(V, v=0):
    """Theorem C path at vertex v: C_i = unit(cos i th, sin i th, cos 3 i th, sin 3 i th), th = pi (V+1)/V; project onto C_v^perp."""
    th = np.pi * (V + 1) / V; i = np.arange(V)
    C = unit(np.stack([np.cos(i * th), np.sin(i * th), np.cos(3 * i * th), np.sin(3 * i * th)], 1))
    M = C[v]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)]))
    B = Q[:, 1:4].T
    if np.linalg.det(np.vstack([B, M])) < 0: B[0] *= -1           # frame orientation det[B; M] = +1
    P = C[[(v + 1 + l) % V for l in range(V - 1)]]
    return unit(P @ B.T)
def table(g):
    """list of (pair, S, alpha (positive), iota) for crossing pairs."""
    out = []
    for (i, j) in pairs(len(g)):
        a, b, c, d = g[i - 1], g[i], g[j - 1], g[j]
        dep = np.array([np.linalg.det([b, c, d]), -np.linalg.det([a, c, d]), np.linalg.det([a, b, d]), -np.linalg.det([a, b, c])])
        s = np.sign(dep)
        if (s == s[0]).all(): out.append(((i, j), (i - 1, i, j - 1, j), s[0] * dep / np.abs(dep).max(), -int(s[0])))
    return out
def _feasible(rows, N):
    if not rows: return True
    A = -np.array(rows)
    r = linprog(np.zeros(N), A_ub=A, b_ub=-np.ones(len(rows)), bounds=[(None, None)] * N, method='highs')
    return r.status == 0
def phi_lp(g, return_pattern=False):
    g = np.asarray(g, float); N = len(g); T = table(g); U = len(T)
    if U == 0: return (0, ()) if return_pattern else 0
    L = np.zeros((U, N)); io = np.array([t[3] for t in T])
    for r, (_, S, al, _) in enumerate(T): L[r, list(S)] = al
    # lower bound from random heights
    H = np.random.default_rng(0).standard_normal((N, 400)); sc = (io[:, None] * np.sign(L @ H)).sum(0)
    best = int(sc.max()); bestpat = tuple(np.sign(L @ H[:, sc.argmax()]).astype(int))
    if best == U: return (U, bestpat) if return_pattern else U
    order = list(range(U))
    stack = [((), 0)]          # (chosen signs for order[:len], score so far)
    while stack:
        chosen, s = stack.pop(); d = len(chosen)
        if s + (U - d) <= best: continue
        if d == U:
            best = s; bestpat = chosen; continue
        r = order[d]
        for e in (-io[r], io[r]):                    # push worse first so better is popped first
            ch = chosen + (int(e),); rows = [ch[q] * L[order[q]] for q in range(d + 1)]
            s2 = s + int(e * io[r])
            if s2 + (U - d - 1) <= best: continue
            if _feasible(rows, N): stack.append((ch, s2))
    return (best, bestpat) if return_pattern else best
def triple_roots(gA, gB, eps=1e-12):
    """all (t, triple) with t in (0,1) where det of the triple of (1-t) gA + t gB vanishes."""
    N = len(gA); ts = np.array([0., 1 / 3, 2 / 3, 1.]); out = []
    G = [(1 - t) * gA + t * gB for t in ts]
    for tr in itertools.combinations(range(N), 3):
        vals = [np.linalg.det(Gt[list(tr)]) for Gt in G]
        co = np.polyfit(ts, vals, 3)
        for z in np.roots(co):
            if abs(z.imag) < 1e-9 and eps < z.real < 1 - eps: out.append((float(z.real), tr))
    return sorted(out)
def chirotope(g):
    N = len(g); return tuple(int(np.sign(np.linalg.det(g[list(tr)]))) for tr in itertools.combinations(range(N), 3))
