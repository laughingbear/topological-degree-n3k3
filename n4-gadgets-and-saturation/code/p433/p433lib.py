"""p433lib (P433, Fable 5.2, 2026-12-13): own core library, written new for this round.

Conventions (same as the reviewed setting):
  mask: sorted triple a<b<c has bit C(c,3)+C(b,2)+a; bit 1 <=> chi(a,b,c) = -1.
  4-set S = {a<b<c<d} is POSITIVE when (chi(bcd), -chi(acd), chi(abd), -chi(abc)) has one sign sigma_S; iota_S = -sigma_S.
  ARCS: a list of (u, u+1) label pairs.  A crossing pair is two arcs (u,u+1), (v,v+1) with v >= u+2 whose 4-set is positive.
        For the full path on N labels the arcs are all (i-1, i) and the pair of arcs ending at i < j is called (i, j).
        A window type is given by its runs, e.g. runs (3,4): labels 0..6, arcs inside {0,1,2} and inside {3,4,5,6}.
  cell of a 6-set T: its positive 4-subsets; complements are 2-subsets of T which form one cycle on (some of) T's labels.
  Q: eta in [-1,1] on positive 4-sets; |eta_p - eta_q + eta_r - eta_s| <= 2 for 4 members of a cell in cyclic order.
"""
import itertools
from fractions import Fraction as F
from math import comb
import numpy as np

def tbit(a, b, c):
    return comb(c, 3) + comb(b, 2) + a

def B(n):
    return sum((j - 1) // 2 for j in range(3, n + 1))

def path_arcs(N):
    return [(i - 1, i) for i in range(1, N)]

def runs_arcs(runs):
    arcs = []; s = 0
    for r in runs:
        arcs += [(s + i, s + i + 1) for i in range(r - 1)]
        s += r
    return arcs

def arc_pairs(arcs):
    """all pairs of disjoint arcs, as (4-set, (v1, v2)) with v = upper label of each arc"""
    out = []
    for x in range(len(arcs)):
        for y in range(x + 1, len(arcs)):
            (a, b), (c, d) = arcs[x], arcs[y]
            if c >= b + 1 and len({a, b, c, d}) == 4:
                out.append(((a, b, c, d), (b, d)))
    return out

_C4 = {}; _C6 = {}
def comb4(N):
    if N not in _C4: _C4[N] = list(itertools.combinations(range(N), 4))
    return _C4[N]
def comb6(N):
    if N not in _C6:
        L = []
        for T in itertools.combinations(range(N), 6):
            L.append((T, [(S, tuple(sorted(set(T) - set(S)))) for S in itertools.combinations(T, 4)]))
        _C6[N] = L
    return _C6[N]

def restrict(m, labels):
    L = sorted(labels); r = 0
    for c in range(len(L)):
        for b in range(c):
            for a in range(b):
                if (m >> tbit(L[a], L[b], L[c])) & 1: r |= 1 << tbit(a, b, c)
    return r

def mirror(m, N):
    """chirotope of the reversed path x -> N-1-x (sorted-triple signs; reversal of three labels is odd)"""
    r = 0
    for a, b, c in itertools.combinations(range(N), 3):
        s = (m >> tbit(N - 1 - c, N - 1 - b, N - 1 - a)) & 1
        if not s: r |= 1 << tbit(a, b, c)          # sign flips
    return r

def negate(m, N):
    return m ^ ((1 << comb(N, 3)) - 1)

def from_vectors(G):
    N = len(G); m = 0
    for a, b, c in itertools.combinations(range(N), 3):
        A, Bv, C = G[a], G[b], G[c]
        d = (A[0] * (Bv[1] * C[2] - Bv[2] * C[1]) - A[1] * (Bv[0] * C[2] - Bv[2] * C[0]) + A[2] * (Bv[0] * C[1] - Bv[1] * C[0]))
        assert d != 0, ('degenerate', a, b, c)
        if d < 0: m |= 1 << tbit(a, b, c)
    return m

class Chi:
    def __init__(self, N, m, arcs=None, cells=True):
        self.N = N; self.n = N - 1; self.m = m
        self.arcs = path_arcs(N) if arcs is None else arcs
        ch = {}
        for a, b, c in itertools.combinations(range(N), 3):
            ch[(a, b, c)] = -1 if (m >> tbit(a, b, c)) & 1 else 1
        self.ch = ch
        sig = {}
        for S in comb4(N):
            a, b, c, d = S
            l0 = ch[(b, c, d)]
            if -ch[(a, c, d)] == l0 and ch[(a, b, d)] == l0 and -ch[(a, b, c)] == l0: sig[S] = l0
        self.sig = sig
        self.iota = {}; self.pair = {}
        for S, p in arc_pairs(self.arcs):
            if S in sig: self.iota[S] = -sig[S]; self.pair[p] = S
        self.U = len(self.iota)
        self.cells = {}
        if cells:
            for T, subs in comb6(N):
                mem = [(S, cp) for S, cp in subs if S in sig]
                if len(mem) >= 4: self.cells[T] = self._order(mem)
                elif mem: self.cells[T] = [S for S, _ in mem]
    @staticmethod
    def _order(mem):
        """mem: list of (4-set, complementary pair).  The pairs form one cycle; return the 4-sets in cyclic order."""
        adj = {}
        for k, (S, (x, y)) in enumerate(mem):
            adj.setdefault(x, []).append(k); adj.setdefault(y, []).append(k)
        for v, e in adj.items(): assert len(e) == 2, ('not a cycle', mem)
        order = [0]; S0, (x, y) = mem[0]; v = y; cur = 0
        while True:
            e = adj[v]; nxt = e[0] if e[0] != cur else e[1]
            if nxt == 0: break
            order.append(nxt); px = mem[nxt][1]; v = px[0] if px[1] == v else px[1]; cur = nxt
            assert len(order) <= len(mem)
        assert len(order) == len(mem), ('not one cycle', mem)
        return [mem[k][0] for k in order]
    def table(self):
        return sorted(self.pair)
    def rows(self, only=None):
        R = []
        for T, c in self.cells.items():
            if only is not None and T not in only: continue
            L = len(c)
            if L < 4: continue
            for q in itertools.combinations(range(L), 4): R.append((T, (c[q[0]], c[q[1]], c[q[2]], c[q[3]])))
        return R
    # ---- path helpers (arcs = full path)
    def band(self, e, k=2):
        n = self.n
        if e == 'L': return [p for p in self.pair if p[0] <= k]
        return [p for p in self.pair if p[1] >= n - k + 1]

COEF = (1, -1, 1, -1)

def propagate(ch, fixed, only=None):
    """Integer bound propagation on Q with eta fixed (+-1) on the 4-sets of `fixed`.
    Returns (conflict, provenance = frozenset of 6-sets used) ; sound: a conflict proves that no eta in Q has those values."""
    lo = {}; hi = {}; plo = {}; phi = {}
    for S, v in fixed.items(): lo[S] = hi[S] = v; plo[S] = phi[S] = frozenset()
    rows = ch.rows(only)
    bymem = {}
    for k, (T, mem) in enumerate(rows):
        for S in mem: bymem.setdefault(S, []).append(k)
    queue = [k for k, (T, mem) in enumerate(rows) if sum(1 for S in mem if S in fixed) >= 3]
    inq = set(queue); E = frozenset()
    while queue:
        k = queue.pop(); inq.discard(k); T, mem = rows[k]
        mn = []; mx = []; pmn = []; pmx = []
        for S, c in zip(mem, COEF):
            l = lo.get(S, -1); h = hi.get(S, 1)
            if c == 1: mn.append(l); mx.append(h); pmn.append(plo.get(S, E)); pmx.append(phi.get(S, E))
            else: mn.append(-h); mx.append(-l); pmn.append(phi.get(S, E)); pmx.append(plo.get(S, E))
        smin = sum(mn); smax = sum(mx)
        if smin > 2: return True, frozenset({T}).union(*pmn)
        if smax < -2: return True, frozenset({T}).union(*pmx)
        for i, (S, c) in enumerate(zip(mem, COEF)):
            ub = 2 - (smin - mn[i])            # c*eta_S <= ub
            lb = -2 - (smax - mx[i])           # c*eta_S >= lb
            ch_ = False
            if ub < mx[i]:
                pr = frozenset({T}).union(*[pmn[j] for j in range(4) if j != i])
                if c == 1: hi[S] = ub; phi[S] = pr
                else: lo[S] = -ub; plo[S] = pr
                ch_ = True
            if lb > mn[i]:
                pr = frozenset({T}).union(*[pmx[j] for j in range(4) if j != i])
                if c == 1: lo[S] = lb; plo[S] = pr
                else: hi[S] = -lb; phi[S] = pr
                ch_ = True
            if ch_:
                if lo.get(S, -1) > hi.get(S, 1):
                    return True, frozenset({T}) | plo.get(S, E) | phi.get(S, E)
                for k2 in bymem[S]:
                    if k2 not in inq: inq.add(k2); queue.append(k2)
    return False, None

def minimise(ch, fixed, prov):
    """greedy: drop 6-sets from the witness while the conflict remains"""
    cur = set(prov)
    for T in sorted(prov, reverse=True):
        if len(cur) == 1: break
        t = cur - {T}
        c, p = propagate(ch, {S: v for S, v in fixed.items() if any(set(S) <= set(W) for W in t)}, only=t)
        if c: cur = set(p)
    return frozenset(cur)

def lp_exact(ch, obj=None, dens=(1, 2, 3, 6, 12, 60, 420, 5040, 10 ** 6), only=None):
    """max over Q of sum_S obj[S]*eta_S (default: iota on crossing sets).
    Returns dict(val (exact or None), up (exact dual bound), lo (exact primal value), y {row index: Fraction}, rows, x)."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, vstack
    if obj is None: obj = dict(ch.iota)
    obj = {S: v for S, v in obj.items() if v}
    R = ch.rows(only)
    var = sorted(set(obj) | {S for _, mem in R for S in mem}); ix = {S: k for k, S in enumerate(var)}
    nv, nr = len(var), len(R)
    if nv == 0: return dict(val=F(0), up=F(0), lo=F(0), y={}, rows=R, x={})
    c = np.zeros(nv)
    for S, v in obj.items(): c[ix[S]] = v
    if nr:
        ri = np.repeat(np.arange(nr), 4); ci = np.array([ix[S] for _, mem in R for S in mem]); vi = np.tile(np.array([1.0, -1.0, 1.0, -1.0]), nr)
        A = coo_matrix((vi, (ri, ci)), shape=(nr, nv)).tocsr()
        res = linprog(-c, A_ub=vstack([A, -A]), b_ub=np.full(2 * nr, 2.0), bounds=(-1, 1), method='highs')
        assert res.status == 0, res.message
        mg = res.ineqlin.marginals; yf = -(mg[:nr] - mg[nr:])          # y_r >= 0 pushes row r down
    else:
        res = linprog(-c, bounds=(-1, 1), method='highs'); assert res.status == 0; yf = np.zeros(0)
    xf = res.x; cF = {S: F(int(v)) if float(v).is_integer() else F(v) for S, v in obj.items()}
    best = dict(up=None, lo=None, y=None, x=None)
    for den in dens:
        y = {r: F(float(v)).limit_denominator(den) for r, v in enumerate(yf) if abs(v) > 1e-9}
        y = {r: v for r, v in y.items() if v != 0}
        resid = dict(cF); tot = F(0)
        for r, v in y.items():
            tot += abs(v)
            for S, w in zip(R[r][1], COEF): resid[S] = resid.get(S, F(0)) - v * w
        up = 2 * tot + sum(abs(v) for v in resid.values())
        if best['up'] is None or up < best['up']: best['up'] = up; best['y'] = y
        x = [min(F(1), max(F(-1), F(float(v)).limit_denominator(den))) for v in xf]
        ok = True
        for _, mem in R:
            s = x[ix[mem[0]]] - x[ix[mem[1]]] + x[ix[mem[2]]] - x[ix[mem[3]]]
            if s > 2 or s < -2: ok = False; break
        if ok:
            lo = sum(cF[S] * x[ix[S]] for S in cF)
            if best['lo'] is None or lo > best['lo']: best['lo'] = lo; best['x'] = {S: x[ix[S]] for S in var}
        if best['lo'] is not None and best['lo'] == best['up']: break
    best['val'] = best['up'] if (best['lo'] is not None and best['lo'] == best['up']) else None
    best['rows'] = R
    return best

def local_saving(ch, obj, y, R):
    """exact saving proved by the dual vector y using only the rows it touches: (sum of |obj| on touched sets) - (2 sum|y| + residual
    on touched sets).  Depends only on the triples inside the touched 6-sets.  Returns (saving, set of 6-sets)."""
    touched = {}; tot = F(0); W = set()
    for r, v in y.items():
        T, mem = R[r]; W.add(T); tot += abs(v)
        for S, w in zip(mem, COEF): touched[S] = touched.get(S, F(0)) + v * w
    sav = F(0)
    for S, a in touched.items():
        c = F(obj.get(S, 0)); sav += abs(c) - abs(c - a)
    return sav - 2 * tot, frozenset(W)

def free_test(ch, fixed=None, use_lp=True):
    """Is eta = iota on the crossing sets (or the given `fixed` values) feasible in Q?
    Returns (verdict, witness): ('notfree', frozenset of 6-sets, kind) / ('free', point) / ('undecided', None)."""
    if fixed is None: fixed = dict(ch.iota)
    if not fixed: return ('free', {}, 'empty')
    c, prov = propagate(ch, fixed)
    if c:
        return ('notfree', minimise(ch, fixed, prov), 'prop')
    if not use_lp: return ('undecided', None, 'noprop')
    r = lp_exact(ch, obj=fixed)
    Ufix = len(fixed)
    if r['lo'] is not None and r['lo'] == Ufix: return ('free', r['x'], 'lp')
    if r['y']:
        sav, W = local_saving(ch, fixed, r['y'], r['rows'])
        if sav > 0: return ('notfree', W, 'lp')
    return ('undecided', None, 'lp')

def phi(ch):
    return lp_exact(ch)
