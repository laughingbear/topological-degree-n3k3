"""Referee's own SAT encoder for the relaxation of CLAIMS.md section 0b.  Written before reading ours/.
Differences from the authors' description: Grassmann-Pluecker relations written as 16 blocking clauses of
length 6 each (no auxiliary product variables); cardinality by a full two-sided TOTALIZER written here by hand
(not sequential counters, not pysat.card); orientation eps_G taken from the referee's exact rational routine;
default solver Glucose 4 (authors: CaDiCaL 1.5.3).  Only pysat.solvers is imported (as a solver backend)."""
import sys, time
from itertools import combinations, product
sys.path.insert(0, '/home/claude/referee')
from ref_core import eps_table, facets_of


def perm_sign(t):
    s = 1
    t = list(t)
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]:
                s = -s
    return s


class Enc:
    def __init__(self, V):
        self.V = V
        self.cl = []
        self.var = {}
        for S in combinations(range(V), 4):
            self.var[S] = len(self.var) + 1
        self.nv = len(self.var)          # every later variable is drawn from self.new()
        self.auxcache = {}
        self.gp()

    def new(self):
        self.nv += 1
        return self.nv

    def lit(self, tup, want):
        """literal that is true iff sign det(C_tup) (rows in the given order) == want (+1/-1)"""
        S = tuple(sorted(tup))
        s = perm_sign(tup) * want
        return self.var[S] if s > 0 else -self.var[S]

    # ---- three-term Grassmann-Pluecker relations ----
    def gp(self):
        V = self.V
        for sg in combinations(range(V), 2):
            rest = [x for x in range(V) if x not in sg]
            for a, b, c, d in combinations(rest, 4):
                terms = [(+1, sg + (a, b), sg + (c, d)), (-1, sg + (a, c), sg + (b, d)), (+1, sg + (a, d), sg + (b, c))]
                # each term's sign = coef * chi~(X) * chi~(Y); forbid (+,+,+) and (-,-,-)
                for target in (1, -1):
                    for ch in product((1, -1), repeat=3):
                        clause = []
                        for (coef, X, Y), sx in zip(terms, ch):
                            sy = target * coef * sx          # chi~(X)=sx, chi~(Y)=sy  => term sign = target
                            clause.append(-self.lit(X, sx))
                            clause.append(-self.lit(Y, sy))
                        self.cl.append(clause)

    # ---- M_4(v) on the polytope with vertex set verts ----
    def hit_lits(self, verts, v):
        """returns list of (p_G, n_G) auxiliary variables, one pair per facet G of polytope(verts) not containing v:
        p_G <=> (-C_v in open cone of C_G and s_G=+1), n_G <=> (... and s_G=-1)."""
        tab = eps_table(self.V, tuple(verts))
        out = []
        for G, e in sorted(tab.items()):
            if v in G:
                continue
            key = (G, v, e)
            if key not in self.auxcache:
                ls = [self.lit(G, e)]                      # chi(G) = eps  (so s_G = +1)
                for i in range(4):
                    T = list(G)
                    T[i] = v
                    ls.append(self.lit(tuple(T), -e))      # chi~(G with g_i -> v) = -chi(G)
                p = self.new()
                n = self.new()
                for l in ls:
                    self.cl.append([-p, l])
                    self.cl.append([-n, -l])
                self.cl.append([p] + [-l for l in ls])
                self.cl.append([n] + [l for l in ls])
                self.auxcache[key] = (p, n)
            out.append(self.auxcache[key])
        return out

    def totalizer(self, lits):
        def build(ls):
            if len(ls) == 1:
                return list(ls)
            h = len(ls) // 2
            A = build(ls[:h])
            B = build(ls[h:])
            O = [self.new() for _ in range(len(A) + len(B))]
            for i in range(len(A) + 1):
                for j in range(len(B) + 1):
                    if i + j >= 1:           # (>=i in A) & (>=j in B) -> (>=i+j in O)
                        c = [O[i + j - 1]]
                        if i:
                            c.append(-A[i - 1])
                        if j:
                            c.append(-B[j - 1])
                        self.cl.append(c)
                    if i + j < len(O):       # not(>=i+1 in A) & not(>=j+1 in B) -> not(>=i+j+1 in O)
                        c = [-O[i + j]]
                        if i < len(A):
                            c.append(A[i])
                        if j < len(B):
                            c.append(B[j])
                        self.cl.append(c)
            return O
        return build(list(lits))

    def m4_counter(self, verts, v):
        key = ('tot', tuple(verts), v)
        if key not in self.auxcache:
            hl = self.hit_lits(verts, v)
            lits = [p for p, n in hl] + [-n for p, n in hl]
            self.auxcache[key] = (self.totalizer(lits), len(hl))
        return self.auxcache[key]

    def pm(self, verts, v):
        hl = self.hit_lits(verts, v)
        return [p for p, n in hl], [n for p, n in hl]

    def diff_le(self, plus, minus, K):
        """assert  #plus - #minus <= K  (fresh totalizer)"""
        O = self.totalizer(list(plus) + [-m for m in minus])
        k = K + len(minus)
        if k < 0:
            self.cl.append([])
        elif k < len(O):
            self.cl.append([-O[k]])

    def diff_ge(self, plus, minus, K):
        self.diff_le(minus, plus, -K)

    def le_lit(self, verts, v, m):
        """None = trivially true, False = trivially false, else a literal equivalent to M4(v) <= m"""
        O, N = self.m4_counter(verts, v)
        k = m + N                  # sum <= k
        if k < 0:
            return False
        if k < len(O):
            return -O[k]
        return None

    def ge_lit(self, verts, v, m):
        O, N = self.m4_counter(verts, v)
        k = m + N                  # sum >= k
        if k > len(O):
            return False
        if k >= 1:
            return O[k - 1]
        return None

    def _assert(self, l):
        if l is False:
            self.cl.append([])
        elif l is not None:
            self.cl.append([l])

    def m4_le(self, verts, v, m):
        self._assert(self.le_lit(verts, v, m))

    def m4_ge(self, verts, v, m):
        self._assert(self.ge_lit(verts, v, m))

    def m4_eq(self, verts, v, m):
        self.m4_le(verts, v, m)
        self.m4_ge(verts, v, m)


def without(V, S):
    return tuple(i for i in range(V) if i not in S)


def build(V, mode, d, B=None, opts=None):
    """B = cost threshold: we ask for cost >= B+1 (claims use B=b; controls B=b-1)."""
    b = (V - 3) // 2
    if B is None:
        B = b
    E = Enc(V)
    full = tuple(range(V))
    if mode == 'none':                      # deg = d seen from every vertex
        for v in full:
            E.m4_eq(full, v, d)
    elif mode == 'ge':                      # deg >= d seen from every vertex (replaces the interval argument)
        for v in full:
            E.m4_ge(full, v, d)
    elif mode == 'adj':                     # claim 3
        for v in full:
            E.m4_eq(full, v, d)
        for j in range(V):
            S = (j, (j + 1) % V)
            vs = without(V, S)
            for v in vs:
                E.m4_le(vs, v, d - B - 1)
    elif mode == 'view':                    # claim 4: only vertex 0
        E.m4_eq(full, 0, d)
        for j in range(1, V - 1):
            E.m4_le(without(V, (j, j + 1)), 0, d - B - 1)
    elif mode == 'all':                     # claim 2: all pairs, all views
        for v in full:
            E.m4_eq(full, v, d)
        for j in range(V):
            for k in range(j + 1, V):
                vs = without(V, (j, k))
                for v in vs:
                    E.m4_le(vs, v, d - B - 1)
    elif mode == 'single':                  # claim 1: c_0 >= B+1
        for v in full:
            E.m4_eq(full, v, d)
        vs = without(V, (0,))
        for v in vs:
            E.m4_le(vs, v, d - B - 1)
    elif mode.startswith('win'):            # claim 5d: W consecutive pairs j=0..W-1 all cost >= B+1
        W = int(mode[3:])
        for v in full:
            E.m4_eq(full, v, d)
        for j in range(W):
            vs = without(V, (j, (j + 1) % V))
            for v in vs:
                E.m4_le(vs, v, d - B - 1)
    elif mode == 'sum':                     # claim 5b: sum_j a_j >= B+1, here B is passed as the full bound
        for v in full:
            E.m4_eq(full, v, d)
        P, M = [], []
        for j in range(V):
            vs = without(V, (j, (j + 1) % V))
            p0, m0 = E.pm(vs, vs[0])
            for v in vs[1:]:
                p, m = E.pm(vs, v)
                E.diff_le(p + m0, m + p0, 0)
                E.diff_ge(p + m0, m + p0, 0)
            P += p0; M += m0
        E.diff_le(P, M, V * d - B - 1)
    elif mode == 'greedy':                  # claim 5c: vertex 0 cheapest, both pairs through 0 cost >= B+1
        for v in full:
            E.m4_eq(full, v, d)
        ref = []
        for j in range(V):
            vs = without(V, (j,))
            p0, m0 = E.pm(vs, vs[0])
            for v in vs[1:]:
                p, m = E.pm(vs, v)
                E.diff_le(p + m0, m + p0, 0)
                E.diff_ge(p + m0, m + p0, 0)
            ref.append((p0, m0))
        for j in range(1, V):               # deg(without 0) >= deg(without j)
            E.diff_ge(ref[0][0] + ref[j][1], ref[0][1] + ref[j][0], 0)
        for S in ((V - 1, 0), (0, 1)):
            vs = without(V, S)
            for v in vs:
                E.m4_le(vs, v, d - B - 1)
    else:
        raise ValueError(mode)
    return E


def solve(E, solver='g4', assumptions=()):
    from pysat.solvers import Solver
    t = time.time()
    with Solver(name=solver, bootstrap_with=E.cl) as s:
        r = s.solve(assumptions=list(assumptions))
        model = s.get_model() if r else None
    return r, time.time() - t, model


if __name__ == '__main__':
    V = int(sys.argv[1]); mode = sys.argv[2]; shift = int(sys.argv[3]); solver = sys.argv[4]
    b = (V - 3) // 2
    for d in map(int, sys.argv[5:]):
        t0 = time.time()
        E = build(V, mode, d, b + shift)
        r, ts, _ = solve(E, solver)
        print("REF V=%d mode=%s B=b%+d=%d d=%d solver=%s: %s  (vars %d, clauses %d, solve %.1fs, total %.1fs)" % (
            V, mode, shift, b + shift, d, solver, 'SAT' if r else 'UNSAT', E.nv, len(E.cl), ts, time.time() - t0), flush=True)
