# Referee encoder (combined review 2026-12-08), written from the records' definitions, not from the package code.
#   chirotope variables: one Boolean per sorted 4-set; chi(ordered tuple) = variable * sign of the sorting permutation
#   3-term Grassmann-Pluecker on a 6-set S: for every 2-subset s of S and the other four a<b<c<d,
#       X = chi(s,a,b)chi(s,c,d), Y = chi(s,a,c)chi(s,b,d), Z = chi(s,a,d)chi(s,b,c);  X - Y + Z = 0 for determinants,
#       so the sign patterns (X,Y,Z) = (+,-,+) and (-,+,-) are forbidden (16 clauses).
#   cell (i,c) = facet G = (i,i+1,c,c+1), eps = +1; sink of 0 iff chi(G with entry k replaced by 0, in place) = -chi(G), k = 0..3;
#       signed sink = chi(G) then, else 0.  One-directional literals: p -> positive sink, negative sink -> n;
#       "gain >= g" for a set of cells is  sum p + sum (not n) >= g + #cells   (exact for >=, see report B1).
#   cardinality: totalizer (the package uses seqcounter).
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType, ITotalizer


def perm_sign(t):
    """sign of the permutation that sorts t (distinct entries), by cycle count."""
    order = sorted(range(len(t)), key=lambda i: t[i]); seen = [False] * len(t); s = 1
    for i in range(len(t)):
        if not seen[i]:
            j = i; ln = 0
            while not seen[j]: seen[j] = True; j = order[j]; ln += 1
            if ln % 2 == 0: s = -s
    return s


class Enc:
    def __init__(self):
        self.var = {}; self.nv = 0; self.cl = []; self.done6 = set(); self.nrel = 0

    def new(self): self.nv += 1; return self.nv

    def chi(self, t):
        S = tuple(sorted(t))
        if S not in self.var: self.var[S] = self.new()
        return self.var[S] * perm_sign(t)

    def gp6(self, S):
        S = tuple(sorted(S)); assert len(set(S)) == 6
        if S in self.done6: return
        self.done6.add(S)
        for s in itertools.combinations(S, 2):
            a, b, c, d = [x for x in S if x not in s]
            pairs = [(self.chi(s + (a, b)), self.chi(s + (c, d))), (self.chi(s + (a, c)), self.chi(s + (b, d))),
                     (self.chi(s + (a, d)), self.chi(s + (b, c)))]
            self.nrel += 1
            for target in ((1, -1, 1), (-1, 1, -1)):            # forbidden (X, Y, Z)
                for u in itertools.product((1, -1), repeat=3):   # value of the first literal of each product
                    clause = []
                    for (l1, l2), tg, u1 in zip(pairs, target, u):
                        u2 = tg * u1                              # l1 = u1 and l2 = u2 gives product tg
                        clause += [-l1 * u1, -l2 * u2]            # negate the assignment
                    self.cl.append(clause)

    def cell(self, i, c):
        """returns (p, n) for the cell (i, i+1, c, c+1) seen from vertex 0."""
        G = (i, i + 1, c, c + 1); g = self.chi(G)
        h = [self.chi(G[:k] + (0,) + G[k + 1:]) for k in range(4)]
        p = self.new(); n = self.new()
        self.cl.append([-p, g]); self.cl += [[-p, -x] for x in h]     # p -> chi(G) = + and all four substitutions = -
        self.cl.append([n, g] + [-x for x in h])                      # chi(G) = - and all four substitutions = +  ->  n
        return p, n

    def column(self, R, c):
        """gain literals of column c, rows 1..R:  gain >= g  <=>  #true >= g + R."""
        L = []
        for i in range(1, R + 1):
            p, n = self.cell(i, c); L += [p, -n]
        return L

    def atleast(self, lits, bound):
        if bound <= 0: return
        if bound > len(lits): self.cl.append([]); return
        e = CardEnc.atleast(lits=lits, bound=bound, top_id=self.nv, encoding=EncType.totalizer)
        self.nv = max(self.nv, e.nv); self.cl += e.clauses

    def solve(self, assumptions=()):
        with Cadical153(bootstrap_with=self.cl) as so:
            r = so.solve(assumptions=list(assumptions)); m = so.get_model() if r else None
        return r, m

    def value(self, m, t):
        l = self.chi(t); return (1 if m[abs(l) - 1] > 0 else -1) * (1 if l > 0 else -1)

    def true_gain(self, m, R, c):
        """exact signed-sink sum of column c in a model (independent of p/n)."""
        w = 0
        for i in range(1, R + 1):
            G = (i, i + 1, c, c + 1); g = self.value(m, G)
            if all(self.value(m, G[:k] + (0,) + G[k + 1:]) == -g for k in range(4)): w += g
        return w


# ---------------- relation systems ----------------
def sys_allgp(e, V):
    for S in itertools.combinations(range(V), 6): e.gp6(S)

def sys_FR(e, R, cols, variant="full"):
    """full : every 6-subset of {0..R} + {c, c+1}, per column c (record's definition; = p296_lawcheck, p293_jj2 (i))
       p291 : A4+{c,c+1}, A5+{c}, A6 (what p291_rung4.py builds: no A5+{last column + 1})
       views: A4+{c,c+1} only (what p293g/h/i build)"""
    anc = list(range(R + 1))
    for c in cols:
        if variant == "full":
            for S in itertools.combinations(anc + [c, c + 1], 6): e.gp6(S)
        else:
            for A in itertools.combinations(anc, 4): e.gp6(A + (c, c + 1))
            if variant == "p291":
                for A in itertools.combinations(anc, 5): e.gp6(A + (c,))
    if variant == "p291":
        for A in itertools.combinations(anc, 6): e.gp6(A)

def sys_two_sets(e, R, cols, which=(1, 2)):
    for c in cols:
        if 1 in which: e.gp6((0, 1, R, R + 1, c, c + 1))
        if 2 in which: e.gp6((0, R - 1, R, R + 1, c, c + 1))

def Lj(j, k): return j * ((k + 2) // 2) + (k - 1) // 2


def max_total(e, R, cols, lo=None, hi=None, check_models=True):
    """max total gain of the columns under the clauses already in e. Returns (max, list of (bound, SAT?))."""
    lits = []
    for c in cols: lits += e.column(R, c)
    N = len(lits); k = len(cols)
    tot = ITotalizer(lits=[-l for l in lits], ubound=N, top_id=e.nv)     # number of FALSE gain literals
    log = []
    with Cadical153(bootstrap_with=e.cl + tot.cnf.clauses) as so:
        def sat(g):                                                      # total gain >= g  <=>  #false <= N - (g + R k)
            b = N - (g + R * k)
            if b < 0: return False
            if b >= N: return so.solve()
            r = so.solve(assumptions=[-tot.rhs[b]])
            if r and check_models:
                m = so.get_model(); tg = sum(e.true_gain(m, R, c) for c in cols); assert tg >= g, (tg, g)
            return r
        g = (R // 2) * k if hi is None else hi
        while True:
            r = sat(g); log.append((g, r))
            if r: break
            g -= 1
    tot.delete()
    return g, log


def word_sat(e, R, J, word):
    """word = list of ints or None ('x'); per-column gain >= letter. Returns SAT?"""
    for t, w in enumerate(word):
        L = e.column(R, J + t)
        if w is not None: e.atleast(L, w + R)
    r, m = e.solve()
    if r:
        for t, w in enumerate(word):
            if w is not None: assert e.true_gain(m, R, J + t) >= w
    return r
