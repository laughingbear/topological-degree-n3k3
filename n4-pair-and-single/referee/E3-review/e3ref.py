# e3ref.py -- cold-review referee encoder for Theorem E3 / E3' (2026-12-03).  Written from the conventions stated in the header of
# refenc.py (sign function on 4-subsets, twists, (R), three-term GP, fan slot = facet tuple + three substitutions).
# Shares no code with tchain.py, chain3.py, rev.py, refenc.py.  Does not import pysat: it only produces clauses.
import itertools

def perm_sign(T):
    """sign of the permutation sorting T (distinct entries), by cycle-free selection sort"""
    T = list(T); s = 1
    for i in range(len(T)):
        k = min(range(i, len(T)), key=T.__getitem__)
        if k != i: T[i], T[k] = T[k], T[i]; s = -s
    return s

NAMES = ('ym', 'y', 'x', 'xp', 'tm', 't', 'tp')
def labels(V, t): return dict(zip(NAMES, (V - 1, 0, 1, 2, t - 1, t, t + 1)))
TWIST = lambda u, t: frozenset() if u == 0 else (frozenset({0}) if u == 1 else frozenset({0, 1}))
def fan_edges(V, u): return [(u + k) % V for k in range(2, V - 2)]          # slot j = edge (j, j+1), j = u+2 .. u-3

def facet_and_subs(V, u, j):
    """facet of the edges (u-1,u) and (j,j+1): the edge with the smaller start label first; then u+1 put in place of each entry != u"""
    e1 = ((u - 1) % V, u % V); e2 = (j % V, (j + 1) % V)
    g = e1 + e2 if e1[0] < e2[0] else e2 + e1
    assert len(set(g)) == 4
    subs = []
    for pos in range(4):
        if g[pos] != u % V:
            h = list(g); h[pos] = (u + 1) % V; subs.append(tuple(h))
    assert len(subs) == 3
    return g, subs

class Enc:
    """clauses over the bracket variables of chi; U = (0, 1, t)"""
    def __init__(self, V, t):
        self.V, self.t = V, t; self.U = {0, 1, t}; self.ids = {}; self.n = 0; self.cl = []; self.rel_log = []; self.slotvars = {}
        self._r = set(); self._g = set()
    def fresh(self): self.n += 1; return self.n
    def var(self, S):
        S = tuple(sorted(S)); assert len(set(S)) == 4
        if S not in self.ids: self.ids[S] = self.fresh()
        return self.ids[S]
    def lit(self, T, N=frozenset()):
        return perm_sign(T) * (-1 if len(set(T) & N) % 2 else 1) * self.var(T)
    def add_R(self, Q):
        Q = tuple(sorted(Q)); L = [(1 if i % 2 == 0 else -1) * self.lit(Q[:i] + Q[i + 1:]) for i in range(5)]
        self.cl.append(list(L)); self.cl.append([-x for x in L]); self.rel_log.append(('R', Q))
    def add_GP(self, six, pair):
        s = tuple(sorted(pair)); a, b, c, d = sorted(set(six) - set(s))
        prods = [((a, b), (c, d), 1), ((a, c), (b, d), -1), ((a, d), (b, c), 1)]
        lits = [(self.lit(s + p), self.lit(s + q), sg) for p, q, sg in prods]
        # forbid: the three signed products all equal
        flat = [l for (l1, l2, _) in lits for l in (l1, l2)]
        for vals in itertools.product((1, -1), repeat=6):
            terms = [vals[2 * i] * vals[2 * i + 1] * lits[i][2] for i in range(3)]
            if terms[0] == terms[1] == terms[2]:
                self.cl.append([-v * l for v, l in zip(vals, flat)])
        self.rel_log.append(('GP', tuple(sorted(six)), s))
    def relations(self, P):
        """the kept relations inside the point set P: (R) on 5-sets meeting U; GP (six-set, pair) with pair meeting U"""
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if set(Q) & self.U and Q not in self._r: self._r.add(Q); self.add_R(Q)
        for six in itertools.combinations(P, 6):
            for pr in itertools.combinations(six, 2):
                if set(pr) & self.U and (six, pr) not in self._g: self._g.add((six, pr)); self.add_GP(six, pr)
    def slot(self, u, j):
        """(p, m): p <-> slot value +1, m <-> slot value -1; value +1 iff facet > 0 and the three substituted brackets < 0 (in chi^N)"""
        key = (u, j % self.V)
        if key in self.slotvars: return self.slotvars[key]
        N = TWIST(u, self.t); g, subs = facet_and_subs(self.V, u, j)
        A = [self.lit(g, N)] + [-self.lit(h, N) for h in subs]            # value +1 iff all of A true; -1 iff all false
        p, m = self.fresh(), self.fresh()
        self.cl += [[-p, a] for a in A] + [[p] + [-a for a in A]]
        self.cl += [[-m, -a] for a in A] + [[m] + list(A)]
        self.slotvars[key] = (p, m); return p, m

def F7(V, t): return [V - 1, 0, 1, 2, t - 1, t, t + 1]
def slots_on_edge(V, t, e): return [(u, e % V) for u in (0, 1, t) if e % V in fan_edges(V, u)]
def split(V, t):
    """my own derivation of the three pieces, as lists of edges (start labels)"""
    return {'FIX': [t - 1, t, V - 1, 0, 1], 'ARC1': list(range(2, t - 1)), 'ARC2': list(range(t + 1, V - 1))}
def arc_points(V, t, arc): return list(range(3, t - 1)) if arc == 1 else list(range(t + 2, V - 1))
def tgt(n): return 3 * n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def local_model(V, t, free, edges):
    """F7 + free points, all kept relations inside, full slot definitions of every fan slot on the listed edges"""
    E = Enc(V, t); F = set(F7(V, t)); assert len(F) == 7 and not F & set(free)
    E.relations(F | set(free)); sl = []
    for e in edges:
        assert {e % V, (e + 1) % V} <= F | set(free)
        sl += [E.slot(u, j) for (u, j) in slots_on_edge(V, t, e)]
    return E, sl

def full_instance(V, t):
    """the transfer family: relations inside F7 + {j, j+1} for every j in Z_V; all slots of the three fans"""
    E = Enc(V, t); F = set(F7(V, t))
    for j in range(V): E.relations(F | {j, (j + 1) % V})
    S = {(u, j): E.slot(u, j) for u in (0, 1, t) for j in fan_edges(V, u)}
    return E, S
