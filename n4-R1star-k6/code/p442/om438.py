"""om438.py -- P438 joint encoder (Fable, written for this record; imports nothing from the package).

Elements 0..m-1 ("positions", path order) plus inf = m.  One Boolean variable per 4-subset of {0..m}; true <=> sign + of the
SORTED 4-tuple.  The inf-sets (a,b,c,m) ARE the rank-3 chirotope: chi(a,b,c) = var(a,b,c,m)  (inf last = lifted point (0,0,0,1)).
Clauses: every 3-term Grassmann-Pluecker relation of rank 4 on m+1 elements, as truth-table clauses over its <= 6 variables:
   for x<y and a<b<c<d outside {x,y}:  [xyab][xycd], -[xyac][xybd], [xyad][xybc]  not all equal.
Relations with y = inf are exactly the rank-3 GP relations of chi (the "rank-3 block").
Domino S = (a<b<c<d):  positive  <=> lambda = (chi(bcd), -chi(acd), chi(abd), -chi(abc)) one-signed
                                 <=> chi(bcd) != chi(acd) != chi(abd) != chi(abc);   forced  <=> var(S) true.
Selectors: for each domino in `doms`, selector P (implies positive) and selector V (implies var(S) true), used as assumptions."""
import itertools

def psign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s

def dominoes(m):
    """all position dominoes {p,p+1,q,q+1}, p+2 <= q, on m points"""
    return [(p, p + 1, q, q + 1) for p in range(m - 1) for q in range(p + 2, m - 1)]

def dom(s):
    """'0145' -> (0,1,4,5)"""
    return tuple(int(c) for c in s)

class Joint:
    def __init__(self, m, doms=None):
        self.m = m; E = list(range(m + 1))
        self.v = {S: k + 1 for k, S in enumerate(itertools.combinations(E, 4))}
        self.nv = len(self.v)
        self.gp = []        # all rank-4 GP clauses
        self.gp3 = []       # the subset coming from relations through inf (rank-3 block)
        self.nrel = 0
        for x, y in itertools.combinations(E, 2):
            rest = [e for e in E if e != x and e != y]
            for a, b, c, d in itertools.combinations(rest, 4):
                self.nrel += 1
                terms = []
                for e, t1, t2 in ((1, (x, y, a, b), (x, y, c, d)), (-1, (x, y, a, c), (x, y, b, d)), (1, (x, y, a, d), (x, y, b, c))):
                    terms.append((e * psign(t1) * psign(t2), self.v[tuple(sorted(t1))], self.v[tuple(sorted(t2))]))
                vs = sorted({w for _, w1, w2 in terms for w in (w1, w2)})
                assert len(vs) == 6
                for bits in itertools.product((1, -1), repeat=6):
                    asg = dict(zip(vs, bits))
                    vals = [c0 * asg[w1] * asg[w2] for c0, w1, w2 in terms]
                    if vals[0] == vals[1] == vals[2]:
                        cl = [-w if asg[w] > 0 else w for w in vs]
                        self.gp.append(cl)
                        if y == m: self.gp3.append(cl)
        self.doms = list(doms) if doms is not None else dominoes(m)
        self.selP = {}; self.selV = {}; self.sel_cl = []
        for S in self.doms:
            a, b, c, d = S
            self.nv += 1; P = self.nv; self.selP[S] = P
            self.nv += 1; V = self.nv; self.selV[S] = V
            t = [self.chi((b, c, d)), self.chi((a, c, d)), self.chi((a, b, d)), self.chi((a, b, c))]
            for u, w in zip(t, t[1:]):                       # P -> (u xor w)
                self.sel_cl += [[-P, u, w], [-P, -u, -w]]
            self.sel_cl.append([-V, self.v[S]])
    def chi(self, t):
        return self.v[tuple(t) + (self.m,)]
    def cnf(self):
        return self.gp + self.sel_cl
    def assume(self, F, pos=True, plus=True, extra_pos=()):
        """assumptions: F positive (pos) and forced + (plus); extra_pos positive only"""
        A = []
        for S in F:
            if pos: A.append(self.selP[S])
            if plus: A.append(self.selV[S])
        for S in extra_pos: A.append(self.selP[S])
        return A
    def plain_cnf(self, F, extra_pos=()):
        """selector-free CNF of JOINT(F) for DRAT: GP clauses + xor clauses + units"""
        cl = [list(c) for c in self.gp]
        for S in list(F) + list(extra_pos):
            a, b, c, d = S
            t = [self.chi((b, c, d)), self.chi((a, c, d)), self.chi((a, b, d)), self.chi((a, b, c))]
            for u, w in zip(t, t[1:]): cl += [[u, w], [-u, -w]]
        for S in F: cl.append([self.v[S]])
        return len(self.v), cl
    def model_to_val(self, model):
        pos = set(x for x in model if x > 0)
        return {S: (1 if k in pos else -1) for S, k in self.v.items()}

def is_positive(chi, S):
    a, b, c, d = S
    lam = (chi[(b, c, d)], -chi[(a, c, d)], chi[(a, b, d)], -chi[(a, b, c)])
    return len(set(lam)) == 1

def gp4_direct(m, val):
    """direct check of every rank-4 3-term GP relation on {0..m}; val: sorted 4-subset -> +-1 (no CNF involved)"""
    def g(t): return psign(t) * val[tuple(sorted(t))]
    E = range(m + 1)
    for x, y in itertools.combinations(E, 2):
        rest = [e for e in E if e not in (x, y)]
        for a, b, c, d in itertools.combinations(rest, 4):
            t1 = g((x, y, a, b)) * g((x, y, c, d)); t2 = -g((x, y, a, c)) * g((x, y, b, d)); t3 = g((x, y, a, d)) * g((x, y, b, c))
            if t1 == t2 == t3: return False
    return True

def write_cnf(path, nv, cl):
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')

GADGETS = {
    'G1': (7, ['0123', '0145', '0156', '1245', '2356']),
    'G2': (7, ['0123', '0145', '0156', '1256', '2345']),
}
H1_NEC = ['0156', '0167', '1234', '1256', '2367']; H1_OPT = ['0134', '1245']
H2_NEC = ['0134', '0156', '0167', '1234', '2356']; H2_OPT = ['1267', '3467']
# path labels of the gadgets (for the mask controls): T and pairs (i,j) -> label 4-set {i-1,i,j-1,j}
LABELS = {
    'G1': ((0, 1, 2, 3, 5, 6, 7), [(1, 3), (1, 6), (1, 7), (2, 6), (3, 7)]),
    'G2': ((0, 1, 2, 3, 6, 7, 8), [(1, 3), (1, 7), (1, 8), (2, 8), (3, 7)]),
    'H1': ((0, 1, 2, 3, 4, 5, 6, 7), [(1, 4), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 7)]),
    'H2': ((0, 1, 2, 3, 4, 6, 7, 8), [(1, 4), (1, 7), (1, 8), (2, 4), (2, 8), (3, 7), (4, 8)]),
}
def pair_to_pos(T, p):
    idx = {x: k for k, x in enumerate(T)}; i, j = p
    return tuple(idx[x] for x in (i - 1, i, j - 1, j))
