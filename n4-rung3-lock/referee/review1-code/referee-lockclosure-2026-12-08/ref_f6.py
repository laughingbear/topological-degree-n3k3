# Referee's independent encoder of ONE column step of the six-view-shape relaxation F6 (cold review of P287, 2026-12-08).
# Written from scratch: own chirotope variable map, own 3-term GP clause generator, own one-directional sink encoding,
# epsilon from the actual geometry of the moment curve (exact integer determinants), totalizer cardinality (not seqcounter).
# Conventions chosen to be semantically comparable with the record: state bit = 1 iff chi(sorted 4-set) = +1.
import itertools
from fractions import Fraction
from pysat.card import CardEnc, EncType

SHAPES = [(0, 1, 2, 3), (0, 2, 3, 4), (0, 3, 4, 5), (0, 4, 5, 6), (0, 1, 3, 5), (0, 1, 5, 6)]
ROWS = 6
TRIPLES = sorted({T for A in SHAPES for T in itertools.combinations(A, 3)})      # 3-subsets of the shapes


def sort_sign(t):
    """sign of the permutation sorting t (distinct ints); 0 if repeated."""
    t = list(t)
    if len(set(t)) < len(t):
        return 0
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]:
                s = -s
    return s


class Chirotope:
    """one boolean variable per 4-subset of range(V); chi(ordered tuple) = sign * variable literal."""
    def __init__(self, V):
        self.V = V
        self.var = {}
        for S in itertools.combinations(range(V), 4):
            self.var[S] = len(self.var) + 1
        self.nvar = len(self.var)

    def chi(self, t):
        s = sort_sign(t)
        assert s != 0
        return s * self.var[tuple(sorted(t))]

    def set_of(self, lit):
        return next(S for S, v in self.var.items() if v == abs(lit))


def det_int(M):
    """exact determinant of a square matrix of ints (Bareiss)."""
    M = [list(map(Fraction, r)) for r in M]
    n = len(M)
    d = Fraction(1)
    for k in range(n):
        piv = next((i for i in range(k, n) if M[i][k] != 0), None)
        if piv is None:
            return 0
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            d = -d
        d *= M[k][k]
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            for j in range(k, n):
                M[i][j] -= f * M[k][j]
    return (d > 0) - (d < 0)


def moment_eps(V):
    """facet orientation of C(V,4) from the geometry: points x_i = (i, i^2, i^3, i^4) on the moment curve, interior point p =
    barycentre.  eps_G = sign det [1 p ; 1 x_g (g in G sorted)], normalised so that eps(0,1,2,3) = +1.
    Returns dict facet(sorted) -> +-1 for all facets {a, a+1, b, b+1} (cyclic)."""
    pts = [(i, i ** 2, i ** 3, i ** 4) for i in range(V)]
    # barycentre times V to stay integral
    p = tuple(sum(x[k] for x in pts) for k in range(4))
    facets = set()
    for a in range(V):
        for b in range(V):
            S = {a, (a + 1) % V, b, (b + 1) % V}
            if len(S) == 4:
                facets.add(tuple(sorted(S)))
    eps = {}
    for G in facets:
        M = [[V] + list(p)] + [[1] + list(pts[g]) for g in G]
        eps[G] = det_int(M)
    norm = eps[(0, 1, 2, 3)]
    return {G: e * norm for G, e in eps.items()}


def gp_relation_clauses(chi, S):
    """all 15 three-term GP relations of the 6-set S: for sigma = 2-subset and {a,b,c,d} = rest (sorted),
    the three products chi(s a b)chi(s c d), -chi(s a c)chi(s b d), chi(s a d)chi(s b c) are not all equal."""
    cl = []
    for sig in itertools.combinations(S, 2):
        a, b, c, d = [x for x in S if x not in sig]
        lits = [chi(sig + (a, b)), chi(sig + (c, d)), chi(sig + (a, c)), chi(sig + (b, d)), chi(sig + (a, d)), chi(sig + (b, c))]
        for signs in itertools.product((1, -1), repeat=6):
            t1 = signs[0] * signs[1]
            t2 = -signs[2] * signs[3]
            t3 = signs[4] * signs[5]
            if t1 == t2 == t3:                         # forbidden sign pattern -> clause excluding it
                cl.append([-l if s == 1 else l for l, s in zip(lits, signs)])
    return cl


def gp_all_clauses(chi, V):
    cl = []
    for S in itertools.combinations(range(V), 6):
        cl += gp_relation_clauses(chi, S)
    return cl


class Column:
    """clauses of one column c of F6: relations on the six 6-sets A + {c, c+1}; sink definitions for cells (i, c), i = 1..6;
    gain >= g as a cardinality constraint.  gain = None: no gain constraint (relations + sink defs only)."""
    def __init__(self, ch, c, gain, top, eps, shapes=SHAPES, relations='F6', card=EncType.totalizer):
        self.chi = ch
        self.c = c
        self.cl = []
        self.rel_sets = []
        if relations == 'F6':
            for A in shapes:
                S = tuple(sorted(A + (c, c + 1)))
                self.rel_sets.append(S)
                self.cl += gp_relation_clauses(ch.chi, S)
        self.p, self.n = [], []
        self.cells = []
        for i in range(1, ROWS + 1):
            G = (i, i + 1, c, c + 1)
            assert c >= i + 2 and c + 1 <= ch.V - 1
            e = eps[G]
            self.cells.append(G)
            top += 1
            p = top
            top += 1
            n = top
            self.p.append(p)
            self.n.append(n)
            sG = e * ch.chi(G)                                   # literal "signed facet sign s_G = +1"
            coords = [ch.chi(G[:k] + (0,) + G[k + 1:]) * ch.chi(G) for k in range(4)]
            # coordinate k of vertex 0 in basis G is negative iff chi(G with g_k -> 0) * chi(G) < 0.
            # The product of two literals is not a literal; encode "coordinate negative" as: the two chi's differ.
            # positive sink (p): s_G = +1 and all four coordinates negative.   p -> sG ; p -> (chi(H_k) != chi(G))
            # negative sink (n): s_G = -1 and all four coordinates negative.   (-sG and all chi(H_k) != chi(G)) -> n
            self.cl.append([-p, sG])
            for k in range(4):
                H = ch.chi(G[:k] + (0,) + G[k + 1:])
                g = ch.chi(G)
                # p -> (H != g):  clauses  (-p | -H | -g) and (-p | H | g)
                self.cl.append([-p, -H, -g])
                self.cl.append([-p, H, g])
            # n <- (-sG) and AND_k (H_k != g).  Introduce d_k <-> (H_k != g) via two-sided xor, then clause.
            ds = []
            for k in range(4):
                H = ch.chi(G[:k] + (0,) + G[k + 1:])
                g = ch.chi(G)
                top += 1
                d = top
                ds.append(d)
                # d <-> (H xor g)
                self.cl += [[-d, H, g], [-d, -H, -g], [d, -H, g], [d, H, -g]]
            self.cl.append([n, sG] + [-d for d in ds])
        self.lits = []
        for p, n in zip(self.p, self.n):
            self.lits += [p, -n]
        if gain is not None:
            enc = CardEnc.atleast(lits=self.lits, bound=gain + ROWS, top_id=top, encoding=card)
            self.cl += enc.clauses
            top = max(top, enc.nv)
        self.top = top

    def chi_vars(self):
        """the chirotope variables (4-subsets) occurring in this column's clauses."""
        out = set()
        for clause in self.cl:
            for l in clause:
                if abs(l) <= self.chi.nvar:
                    out.add(self.chi.set_of(l))
        return out


def word_instance(ch, word, J, eps, top=None, shapes=SHAPES, relations='F6'):
    """clauses for the word at columns J, J+1, ... (letter = gain lower bound; 'x' = none)."""
    top = ch.nvar if top is None else top
    cl = []
    cols = []
    for t, letter in enumerate(word):
        g = None if letter == 'x' else int(letter)
        col = Column(ch, J + t, g, top, eps, shapes, relations)
        cols.append(col)
        cl += col.cl
        top = col.top
    return cl, cols, top


def iface(ch, j):
    """interface coordinates at column j (semantic order: sorted triples, then (0,6,7))."""
    return [ch.var[T + (j,)] for T in TRIPLES] + [ch.var[(0, 6, 7, j)]]


def anchors(ch):
    return [ch.var[A] for A in SHAPES]
