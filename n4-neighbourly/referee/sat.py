"""Referee's own encoder of the relaxation of CLAIMS.md section 2 (written from the text, not from ours/).
Variables: x_S (true <=> chi(S) = +1) for each sorted 4-subset S.
Clauses:  (a) three-term Grassmann-Pluecker sign conditions;
          (b) M_4(v) = d for all v;  optionally |d - M_0(v)| <= floor((3 d_v - 8)/4)  (link bound).
Own totalizer (no pysat.card).  Default solver: CaDiCaL 1.5.3 through python-sat (theirs: Glucose 4.1)."""
import itertools, sys
sys.path.insert(0, '/home/claude/referee')
from lib import orient, sgn, det4
from pysat.solvers import Solver


def perm_sign(t):
    s = 1
    t = list(t)
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]:
                s = -s
    return s


_GP = {}


def subset_index(V):
    return {S: i + 1 for i, S in enumerate(itertools.combinations(range(V), 4))}


def gp_clauses(V):
    """for every pair sigma and a<b<c<d outside sigma:  T1=[s a b][s c d], T2=-[s a c][s b d], T3=[s a d][s b c]
    sum to zero, so they are not all >0 and not all <0."""
    if V in _GP:
        return _GP[V]
    idx = subset_index(V)
    cl = []
    def br(*t):
        return idx[tuple(sorted(t))], perm_sign(t)
    for sg in itertools.combinations(range(V), 2):
        rest = [x for x in range(V) if x not in sg]
        p, q = sg
        for a, b, c, d in itertools.combinations(rest, 4):
            terms = []
            for (x1, y1, x2, y2, c0) in ((a, b, c, d, 1), (a, c, b, d, -1), (a, d, b, c, 1)):
                v1, s1 = br(p, q, x1, y1); v2, s2 = br(p, q, x2, y2)
                terms.append((v1, v2, c0 * s1 * s2))   # T = cc * chi(v1) * chi(v2)
            for want in (1, -1):          # forbid all T == want
                for a3 in itertools.product((1, -1), repeat=3):
                    clause = []
                    for (v1, v2, cc), a1 in zip(terms, a3):
                        # T==want  with chi(v1)=a1  <=> chi(v2) = want*cc*a1 ; clause negates both
                        clause.append(-v1 if a1 > 0 else v1)
                        b1 = want * cc * a1
                        clause.append(-v2 if b1 > 0 else v2)
                    cl.append(clause)
    _GP[V] = cl
    return cl


class Enc:
    def __init__(self, V, facets, solver='cadical153', gp=True, proof=False):
        self.V = V
        self.F = [tuple(G) for G in facets]
        self.o = orient(self.F)
        assert self.o is not None
        self.idx = subset_index(V)
        self.nv = len(self.idx)
        self.clauses = []
        self.gpc = gp_clauses(V) if gp else []
        self.cnt4 = {}   # v -> (outputs, nneg)
        self.cnt0 = {}
        self.cnt3 = {}
        self.dv = [len({x for G in self.F if v in G for x in G}) - 1 for v in range(V)]
        self._ind = {}
        for v in range(V):
            self.cnt4[v] = self._counter(v, 4)
            self.cnt0[v] = self._counter(v, 0)
        self.solver_name = solver
        self.proof = proof
        self.s = None

    # ----- variables
    def new(self):
        self.nv += 1
        return self.nv

    def chi_lit(self, t):
        """literal that is true iff det of the ORDERED tuple t is positive"""
        return self.idx[tuple(sorted(t))] * perm_sign(t)

    def _and(self, lits):
        y = self.new()
        for l in lits:
            self.clauses.append([-y, l])
        self.clauses.append([y] + [-l for l in lits])
        return y

    def indicators(self, v, G, pattern):
        """pattern: tuple of 4 booleans (True = coordinate negative) for the positions of G.
        returns (lit_plus, lit_minus): pattern holds and s-sign chi(G)=+1 / -1."""
        key = (v, G, pattern)
        if key in self._ind:
            return self._ind[key]
        xG = self.idx[G]
        # coordinate i of C_v in basis G is positive iff det(G with g_i replaced by v) * det(G) > 0   (Cramer)
        rep = [self.chi_lit(G[:i] + (v,) + G[i + 1:]) for i in range(4)]
        # chi(G)=+ : coord i negative <=> rep_i false
        yp = self._and([xG] + [(-rep[i] if pattern[i] else rep[i]) for i in range(4)])
        ym = self._and([-xG] + [(rep[i] if pattern[i] else -rep[i]) for i in range(4)])
        self._ind[key] = (yp, ym)
        return yp, ym

    def _signed_lits(self, v, k):
        """literals pos, neg with  M_k(v) = #true(pos) - #true(neg)"""
        pos, neg = [], []
        for G, oG in zip(self.F, self.o):
            if v in G:
                continue
            for negset in itertools.combinations(range(4), k):
                pattern = tuple(i in negset for i in range(4))
                yp, ym = self.indicators(v, G, pattern)
                if oG > 0:
                    pos.append(yp); neg.append(ym)
                else:
                    pos.append(ym); neg.append(yp)
        return pos, neg

    def _totalizer(self, lits):
        """returns outputs r[1..n] (list, r[j-1] true <=> at least j of lits true), both directions"""
        if len(lits) == 1:
            return [lits[0]]
        h = len(lits) // 2
        a = self._totalizer(lits[:h]); b = self._totalizer(lits[h:])
        m, n = len(a), len(b)
        r = [self.new() for _ in range(m + n)]
        for i in range(m + 1):
            for j in range(n + 1):
                # (a>=i & b>=j) -> r>=i+j
                if i + j >= 1:
                    c = [r[i + j - 1]]
                    if i >= 1: c.append(-a[i - 1])
                    if j >= 1: c.append(-b[j - 1])
                    self.clauses.append(c)
                # (a<=i & b<=j) -> r<=i+j   i.e. (not a>=i+1) & (not b>=j+1) -> not r>=i+j+1
                if i + j + 1 <= m + n:
                    c = [-r[i + j]]
                    if i + 1 <= m: c.append(a[i])
                    if j + 1 <= n: c.append(b[j])
                    self.clauses.append(c)
        return r

    def _counter(self, v, k):
        pos, neg = self._signed_lits(v, k)
        lits = pos + [-l for l in neg]
        return (self._totalizer(lits), len(neg))

    def range_assumps(self, cnt, lo, hi):
        """assumption literals for lo <= M <= hi ; returns None if impossible"""
        r, nneg = cnt
        n = len(r)
        lo += nneg; hi += nneg
        if lo > n or hi < 0:
            return None
        a = []
        if lo >= 1:
            a.append(r[lo - 1])
        if hi + 1 <= n:
            a.append(-r[hi])
        return a

    # ----- solving
    def build(self):
        if self.s is None:
            kw = {'with_proof': True} if self.proof else {}
            self.s = Solver(name=self.solver_name, bootstrap_with=self.gpc, **kw)
            self.s.append_formula(self.clauses)
            self._added = len(self.clauses)
        elif self._added < len(self.clauses):
            self.s.append_formula(self.clauses[self._added:])
            self._added = len(self.clauses)

    def degree_assumps(self, d, link=True):
        a = []
        for v in range(self.V):
            x = self.range_assumps(self.cnt4[v], d, d)
            if x is None:
                return None
            a += x
            if link:
                B = (3 * self.dv[v] - 8) // 4
                x = self.range_assumps(self.cnt0[v], d - B, d + B)
                if x is None:
                    return None
                a += x
        return a

    def ask(self, d, link=True, extra=(), fixed_chi=None):
        """returns 'sat' / 'unsat' (never anything else: the solve call is unbounded)"""
        a = self.degree_assumps(d, link)
        if a is None:
            return 'unsat(trivial)'
        self.build()
        a = list(a) + list(extra)
        if fixed_chi is not None:
            a += fixed_chi
        r = self.s.solve(assumptions=a)
        if r is True:
            return 'sat'
        if r is False:
            return 'unsat'
        return 'unknown'

    def chi_of_map(self, C):
        """assumption literals fixing the chirotope to that of the integer matrix C (rows C_v)"""
        out = []
        for S, i in self.idx.items():
            dd = det4(*[C[x] for x in S])
            assert dd != 0
            out.append(i if dd > 0 else -i)
        return out

    def model_chi(self):
        m = self.s.get_model()
        return {S: (1 if m[i - 1] > 0 else -1) for S, i in self.idx.items()}

    def cnf(self, d, link=True, extra=()):
        """full CNF (list of clauses) of the query, assumptions as unit clauses: for DIMACS / proof checking"""
        a = self.degree_assumps(d, link)
        return self.gpc + self.clauses + [[l] for l in a] + [[l] for l in extra], self.nv

    def close(self):
        if self.s is not None:
            self.s.delete(); self.s = None
