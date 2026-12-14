"""lib18.py -- referee batch 18, own library (no package code imported).

Chirotope -> positive 4-sets, iota, cells (cyclic order from the 'share 3 labels' adjacency, checked to be one cycle),
crossing pairs, minors and D2_l, the LP relaxation Q (Lemma 1 rows), exact certificates (Lemma 2) and exact primal points.
"""
import itertools, math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


# ---------------------------------------------------------------- chirotopes
def chi_from_string(N, s):
    T = list(itertools.combinations(range(N), 3))
    assert len(s) == len(T), (len(s), len(T))
    return {t: (1 if c == '+' else -1) for t, c in zip(T, s)}


def chi_to_string(N, chi):
    return ''.join('+' if chi[t] > 0 else '-' for t in itertools.combinations(range(N), 3))


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))


def chi_from_points(g):
    """g: list of 3-vectors of ints or Fractions (exact). Raises if degenerate."""
    N = len(g); chi = {}
    for t in itertools.combinations(range(N), 3):
        d = det3(g[t[0]], g[t[1]], g[t[2]])
        if d == 0: raise ValueError('degenerate triple %s' % (t,))
        chi[t] = 1 if d > 0 else -1
    return chi


def chialt(chi, a, b, c):
    s = 1; L = [a, b, c]
    for i in range(3):
        for j in range(2 - i):
            if L[j] > L[j + 1]: L[j], L[j + 1] = L[j + 1], L[j]; s = -s
    return s * chi[tuple(L)]


class Struct:
    """Everything the edge rule and the LP need, for the path 0-1-...-(N-1)."""

    def __init__(self, N, chi, want_cells=True):
        self.N = N; self.n = N - 1; self.chi = chi
        self.pos = {}      # frozenset -> index
        self.sets = []; self.iota = []
        for S in itertools.combinations(range(N), 4):
            a, b, c, d = S
            v = (chi[(b, c, d)], -chi[(a, c, d)], chi[(a, b, d)], -chi[(a, b, c)])
            if v[0] == v[1] == v[2] == v[3]:
                self.pos[frozenset(S)] = len(self.sets); self.sets.append(S); self.iota.append(-v[0])
        self.P = len(self.sets)
        self.cells = []; self.bad = 0
        if want_cells:
            # 6-sets: group positive sets by the 6-sets containing them
            cont = {}
            for p, S in enumerate(self.sets):
                rest = [x for x in range(N) if x not in S]
                for e in itertools.combinations(rest, 2):
                    cont.setdefault(frozenset(S) | frozenset(e), []).append(p)
            for W, mem in cont.items():
                if len(mem) < 3: self.bad += 1; continue   # never expected (sizes 0 or >= 3)
                order = self._cycle(mem)
                if order is None: self.bad += 1; continue
                if len(order) >= 4: self.cells.append((tuple(sorted(W)), order))   # size 3 imposes nothing
        self.crossing = self.minor_cross(list(range(N)))
        self.U = len(self.crossing)

    def _cycle(self, mem):
        S = {p: set(self.sets[p]) for p in mem}
        adj = {p: [q for q in mem if q != p and len(S[p] & S[q]) == 3] for p in mem}
        if any(len(v) != 2 for v in adj.values()): return None
        order = [mem[0]]; prev = None; cur = mem[0]
        while True:
            nx = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            if nx == mem[0]: break
            order.append(nx); prev, cur = cur, nx
            if len(order) > len(mem): return None
        return order if len(order) == len(mem) else None

    def minor_cross(self, lab):
        """crossing positive sets of the path through labels lab (in order)."""
        out = []
        L = len(lab)
        for i in range(1, L):
            for j in range(i + 2, L):
                S = frozenset((lab[i - 1], lab[i], lab[j - 1], lab[j]))
                if S in self.pos: out.append(self.pos[S])
        return out

    def minor_labels(self, l):
        return [v for v in range(self.N) if v not in (l, l + 1)]

    def xvec(self, cross=None):
        c = [0] * self.P
        for p in (self.crossing if cross is None else cross): c[p] += self.iota[p]
        return c

    def d2vec(self, l):
        c = self.xvec()
        for p in self.minor_cross(self.minor_labels(l)): c[p] -= self.iota[p]
        return c

    def rows(self):
        """Lemma 1 rows a.eta <= 2 as (coefficient dict) list: both signs of eta_p - eta_q + eta_r - eta_s."""
        R = []
        for W, order in self.cells:
            for q4 in itertools.combinations(range(len(order)), 4):
                p, q, r, s = (order[i] for i in q4)
                R.append({p: 1, q: -1, r: 1, s: -1}); R.append({p: -1, q: 1, r: -1, s: 1})
        return R

    def changes_ok(self, eta):
        for W, order in self.cells:
            k = len(order); ch = sum(1 for t in range(k) if eta[order[t]] != eta[order[(t + 1) % k]])
            if ch > 2: return False
        return True


# ---------------------------------------------------------------- LP and exact certificates
def lp_max(c, rows, P, extra_cols=0, aux=None, bounds=None):
    """max c.x, rows (dict list) a.x <= 2, x in [-1,1]^P.  Returns (value, x, y) floats."""
    nr = len(rows)
    if nr:
        I = []; J = []; V = []
        for r, a in enumerate(rows):
            for j, v in a.items(): I.append(r); J.append(j); V.append(v)
        A = coo_matrix((V, (I, J)), shape=(nr, P)).tocsr(); b = np.full(nr, 2.0)
    else:
        A = None; b = None
    res = linprog(-np.array(c, float), A_ub=A, b_ub=b, bounds=[(-1, 1)] * P, method='highs')
    assert res.status == 0, res.message
    y = -res.ineqlin.marginals if nr else np.zeros(0)
    return -res.fun, res.x, y


def certify(c, rows, y, den=10**6):
    """Lemma 2: bound = 2 sum y + ||c - sum y_r a_r||_1, exact in Fractions; y rounded >= 0."""
    yq = []
    for v in y:
        f = Fr(float(v)).limit_denominator(den)
        yq.append(f if f > 0 else Fr(0))
    resid = [Fr(x) for x in c]; used = []
    for r, (a, f) in enumerate(zip(rows, yq)):
        if f == 0: continue
        used.append(r)
        for j, v in a.items(): resid[j] -= f * v
    return 2 * sum(yq) + sum(abs(x) for x in resid), yq, used


def best_certificate(c, rows, y):
    """try several rounding precisions, keep the smallest exact bound."""
    best = None
    for den in (6, 12, 60, 360, 2520, 10**4, 10**6):
        b, yq, used = certify(c, rows, y, den)
        if best is None or b < best[0]: best = (b, yq, used, den)
    return best


def exact_primal(c, rows, x, P, den=10**4):
    """round x to rationals and check feasibility exactly; return value or None."""
    best = (None, None)
    for d in (1, 2, 3, 4, 6, 12, 60, 360, 2520, den):
        xq = [Fr(round(v * d), d) for v in x]
        if any(abs(v) > 1 for v in xq): continue
        if all(sum(v * xq[j] for j, v in a.items()) <= 2 for a in rows):
            val = sum(Fr(ci) * xi for ci, xi in zip(c, xq))
            if best[0] is None or val > best[0]: best = (val, xq)
    return best


def lp_value_exact(st, c=None):
    """LP value of c (default X) over Q(st) with an exact certificate and, if possible, an exact primal point."""
    if c is None: c = st.xvec()
    rows = st.rows()
    val, x, y = lp_max(c, rows, st.P)
    b, yq, used, den = best_certificate(c, rows, y)
    pv, xq = exact_primal(c, rows, x, st.P)
    return dict(float_val=val, bound=b, primal=pv, rows=rows, y=yq, used=used, x=xq)
