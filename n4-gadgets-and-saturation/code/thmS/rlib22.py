"""rlib22.py -- batch-22 referee's own library (written for this review; imports nothing from the package).

Conventions (setting of CLAIMS.md s.0):
  * mask: sorted triple a<b<c is bit C(c,3)+C(b,2)+a; bit 1 <=> chi(a,b,c) = -1.
  * a 4-set S={a<b<c<d} is positive when lambda = (chi(bcd), -chi(acd), chi(abd), -chi(abc)) is one-signed, sigma_S that sign;
    iota_S = -sigma_S.
  * crossing pair (i,j), 1<=i, i+2<=j<=n: its 4-set {i-1,i,j-1,j} is positive.
  * cell of a 6-set T: the positive 4-subsets of T, joined when they share 3 labels (PRIMAL picture); the graph must be one
    cycle (asserted when it has >= 3 members). Rows: any 4 members p,q,r,s in cyclic order, |eta_p-eta_q+eta_r-eta_s| <= 2.
  * Q: eta in [-1,1] on positive 4-sets + rows.  X(eta) = sum over crossing sets of iota*eta.
Exact LP: primal (HiGHS) and an explicitly written dual  min 2|y|_1 + |c - A^T y|_1  (HiGHS) solved separately;
  both rounded to rationals; the primal point is checked against every row and box in exact integers; the dual bound is
  evaluated exactly (it is a valid upper bound for ANY y, feasibility of y is not needed).  'exact' only when they agree.
"""
import itertools
from fractions import Fraction as Fr
from math import comb, lcm
import numpy as np

def tbit(a, b, c):
    return comb(c, 3) + comb(b, 2) + a

def Bn(n):
    return sum((j - 1) // 2 for j in range(3, n + 1))          # ceil((j-2)/2)

def mask_to_chi(N, m):
    """dict sorted triple -> +-1"""
    return {t: (-1 if (m >> tbit(*t)) & 1 else 1) for t in itertools.combinations(range(N), 3)}

def chi_to_mask(N, ch):
    m = 0
    for t, s in ch.items():
        if s < 0: m |= 1 << tbit(*t)
    return m

def sgn3(ch, a, b, c):
    """chi on an arbitrary ordered triple (alternating)"""
    t = (a, b, c); s = tuple(sorted(t))
    # parity of the permutation sorting t
    inv = (a > b) + (a > c) + (b > c)
    return ch[s] * (-1 if inv % 2 else 1)

def gp_ok(N, ch):
    """all 3-term Grassmann-Pluecker relations: for x and distinct a<b<c<d (all != x):
       chi(xab)chi(xcd), -chi(xac)chi(xbd), chi(xad)chi(xbc) are not all equal."""
    for x in range(N):
        rest = [v for v in range(N) if v != x]
        for a, b, c, d in itertools.combinations(rest, 4):
            s1 = sgn3(ch, x, a, b) * sgn3(ch, x, c, d)
            s2 = -sgn3(ch, x, a, c) * sgn3(ch, x, b, d)
            s3 = sgn3(ch, x, a, d) * sgn3(ch, x, b, c)
            if s1 == s2 == s3: return False
    return True

def det3i(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0]) + u[2] * (v[0] * w[1] - v[1] * w[0]))

def vectors_to_chi(G):
    N = len(G); ch = {}; zero = 0
    for t in itertools.combinations(range(N), 3):
        d = det3i(G[t[0]], G[t[1]], G[t[2]])
        if d == 0: zero += 1
        ch[t] = 1 if d > 0 else -1
    return ch, zero

def mirror_chi(N, ch):
    """chirotope of the reversed sequence g'_x = g_{n-x}: chi'(a,b,c) = det(g_{n-a},g_{n-b},g_{n-c}) = -chi(n-c,n-b,n-a)"""
    n = N - 1
    return {(a, b, c): -ch[(n - c, n - b, n - a)] for (a, b, c) in ch}

class Chiro:
    def __init__(self, N, ch, cells=True):
        self.N = N; self.n = N - 1; self.ch = ch
        self.sig = {}
        for S in itertools.combinations(range(N), 4):
            a, b, c, d = S
            lam = (ch[(b, c, d)], -ch[(a, c, d)], ch[(a, b, d)], -ch[(a, b, c)])
            if lam[0] == lam[1] == lam[2] == lam[3]: self.sig[S] = lam[0]
        self.pairs = {}                       # (i,j) -> 4-set, crossing pairs only
        for i in range(1, N):
            for j in range(i + 2, N):
                S = (i - 1, i, j - 1, j)
                if S in self.sig: self.pairs[(i, j)] = S
        self.iota = {S: -self.sig[S] for S in self.pairs.values()}
        self.U = len(self.pairs)
        self.cells = {}
        if cells:
            for T in itertools.combinations(range(N), 6):
                mem = [S for S in itertools.combinations(T, 4) if S in self.sig]
                if len(mem) >= 3: self.cells[T] = cyc_order(mem)
                elif mem: self.cells[T] = mem

    def rows(self, only=None):
        R = []
        for T, c in self.cells.items():
            if only is not None and T not in only: continue
            L = len(c)
            if L < 4: continue
            for q in itertools.combinations(range(L), 4):
                R.append((T, tuple(c[k] for k in q)))
        return R

    def band(self, e):
        n = self.n
        if e == 'L': return [p for p in self.pairs if p[0] <= 2]
        return [p for p in self.pairs if p[1] >= n - 1]

    def arcdeg(self):
        c = [0] * (self.N)                     # c[1..n]
        for (i, j) in self.pairs: c[i] += 1; c[j] += 1
        return c[1:]

def cyc_order(mem):
    """members (4-sets of one 6-set) joined when |S cap S'| = 3; must be a single cycle; return in cyclic order"""
    k = len(mem); adj = [[] for _ in range(k)]
    for x in range(k):
        for y in range(x + 1, k):
            if len(set(mem[x]) & set(mem[y])) == 3: adj[x].append(y); adj[y].append(x)
    assert all(len(a) == 2 for a in adj), ('cell not 2-regular', mem)
    order = [0]; prev = None; cur = 0
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        if nxt == 0: break
        order.append(nxt); prev, cur = cur, nxt
        assert len(order) <= k
    assert len(order) == k, ('cell not one cycle', mem)
    return [mem[x] for x in order]

ROWC = (1, -1, 1, -1)

def to_frac(x, dens):
    out = []
    for D in dens:
        out.append([Fr(v).limit_denominator(D) for v in x])
    return out

def check_point(rows, var, eta):
    """exact check of eta (list of Fractions indexed like var) against boxes and rows"""
    D = 1
    for v in eta: D = lcm(D, v.denominator)
    num = {S: int(v * D) for S, v in zip(var, eta)}
    for v in num.values():
        if abs(v) > D: return False
    for _, mem in rows:
        s = num[mem[0]] - num[mem[1]] + num[mem[2]] - num[mem[3]]
        if abs(s) > 2 * D: return False
    return True

def dual_bound(rows, var, c, y):
    """exact upper bound  2 sum|y_r| + sum_S |c_S - (A^T y)_S|  (valid for any y)"""
    r = {S: Fr(c.get(S, 0)) for S in var}
    tot = Fr(0)
    for (T, mem), yr in zip(rows, y):
        if yr == 0: continue
        tot += 2 * abs(yr)
        for S, a in zip(mem, ROWC): r[S] -= a * yr
    return tot + sum(abs(v) for v in r.values())

def lp(ch, obj=None, only=None, fix=None, want_point=True):
    """max over Q(ch) of sum obj[S] eta_S (default iota on crossing sets); rows from cells in `only` (default all).
    fix: optional dict S -> value (equality constraints, used for freeness tests).
    Returns dict(val, exact, lo, up, eta(dict), y(list), rows)."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    c = dict(ch.iota) if obj is None else {S: v for S, v in obj.items() if v}
    R = ch.rows(only)
    var = sorted(set(c) | {S for _, m in R for S in m} | (set(fix) if fix else set()))
    ix = {S: k for k, S in enumerate(var)}; nv = len(var); nr = len(R)
    if nv == 0:
        return {'rows': R, 'var': var, 'val': Fr(0), 'exact': True, 'lo': Fr(0), 'up': Fr(0), 'y': [], 'eta': {}, 'hiflt': 0.0}
    ri, ci, vv = [], [], []
    for r, (_, mem) in enumerate(R):
        for S, a in zip(mem, ROWC): ri.append(r); ci.append(ix[S]); vv.append(a)
    A = coo_matrix((vv, (ri, ci)), shape=(nr, nv)).tocsr()
    cvec = np.zeros(nv)
    for S, v in c.items(): cvec[ix[S]] = v
    bounds = [(-1, 1)] * nv
    if fix:
        for S, v in fix.items(): bounds[ix[S]] = (v, v)
    from scipy.sparse import vstack
    Aub = vstack([A, -A]) if nr else None
    bub = np.full(2 * nr, 2.0) if nr else None
    res = linprog(-cvec, A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
    out = {'rows': R, 'var': var}
    if res.status == 2:
        out.update(val=None, exact=True, infeasible=True); return out
    assert res.status == 0, res.message
    # --- primal rational point
    lo = None; eta = None
    for cand in to_frac(res.x, (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 20, 30, 60, 120, 420, 840, 2520, 27720, 10 ** 6)):
        if fix and any(cand[ix[S]] != v for S, v in fix.items()): continue
        if check_point(R, var, cand):
            val = sum(Fr(c[S]) * cand[ix[S]] for S in c)
            if lo is None or val > lo: lo, eta = val, cand
    # --- dual LP, solved separately: vars y+ (nr), y- (nr), t (nv);  min 2(y+ + y-) + t
    #     t >= c - A^T(y+ - y-)  ->  -A^T y+ + A^T y- - t <= -c ;   t >= -(c - A^T y) -> A^T y+ - A^T y- - t <= c
    up = None; ybest = None
    if fix:
        up = None  # freeness tests use the primal only
    else:
        from scipy.sparse import hstack, identity
        AT = A.T.tocsr(); I = identity(nv, format='csr')
        M1 = hstack([-AT, AT, -I]); M2 = hstack([AT, -AT, -I])
        Mub = vstack([M1, M2]).tocsr(); bu = np.concatenate([-cvec, cvec])
        cc = np.concatenate([2 * np.ones(2 * nr), np.ones(nv)])
        rd = linprog(cc, A_ub=Mub, b_ub=bu, bounds=[(0, None)] * (2 * nr + nv), method='highs')
        assert rd.status == 0, rd.message
        y = rd.x[:nr] - rd.x[nr:2 * nr]
        for cand in to_frac(y, (1, 2, 3, 4, 6, 12, 60, 420, 2520, 27720, 10 ** 6)):
            b = dual_bound(R, var, c, cand)
            if up is None or b < up: up, ybest = b, cand
            if lo is not None and up == lo: break
        # trivial bound sum |c|
        triv = sum(abs(Fr(v)) for v in c.values())
        if up is None or triv < up: up, ybest = triv, [Fr(0)] * nr
    exact = (lo is not None and up is not None and lo == up)
    if fix: exact = lo is not None
    out.update(val=(lo if exact else None), exact=exact, lo=lo, up=up, y=ybest,
               eta=({S: eta[ix[S]] for S in var} if eta is not None else None), hiflt=-res.fun)
    return out

def free_test(ch):
    """exact: is there eta in Q with eta = iota on every crossing set?  Returns (free, eta or None)."""
    r = lp(ch, fix=dict(ch.iota))
    if r.get('infeasible'): return False, None
    return (r['eta'] is not None), r['eta']

def restrict_chi(ch, labels):
    L = sorted(labels)
    return {(a, b, c): ch[(L[a], L[b], L[c])] for a, b, c in itertools.combinations(range(len(L)), 3)}

def band_lp(C, e):
    """l_e = max over Q(gamma) of sum over E_e of iota*eta (exact)"""
    obj = {C.pairs[p]: C.iota[C.pairs[p]] for p in C.band(e)}
    return lp(C, obj=obj)
