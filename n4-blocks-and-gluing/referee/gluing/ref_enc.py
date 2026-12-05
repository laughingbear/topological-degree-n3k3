# ref_enc.py -- referee's independent encoder for the transfer relaxation (cold review 2026-12-04).
# Written from CLAIMS.md section 0 and the header comment of tp.py; shares no code with tp.py.
# Differences in method from the bundle: brackets are an alternating function evaluated through cycle-parity (not inversion counting);
# GP is generated from the general Grassmann-Pluecker sum over a 3-tuple and a 5-tuple (not hard-wired);
# the maximum is found by core-guided MaxSAT (RC2) or by an explicit evaluator, not by a totalizer with assumptions.
import itertools
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
from pysat.solvers import Solver

def perm_parity(seq):
    """sign of the permutation that sorts seq (distinct entries), via cycle decomposition"""
    srt = sorted(seq); pos = {x: i for i, x in enumerate(srt)}; p = [pos[x] for x in seq]
    seen = [False] * len(p); sign = 1
    for i in range(len(p)):
        if seen[i]: continue
        L = 0; k = i
        while not seen[k]: seen[k] = True; k = p[k]; L += 1
        if L % 2 == 0: sign = -sign
    return sign

class Ref:
    def __init__(self, V):
        self.V = V; self.vid = {}; self.nv = 0; self.hard = []; self.seenR = set(); self.seenGP = set()
    def new(self): self.nv += 1; return self.nv
    def x(self, S):
        S = frozenset(S); assert len(S) == 4
        if S not in self.vid: self.vid[S] = self.new()
        return self.vid[S]
    def br(self, T, N=()):
        """literal of chi^N(T) for an ordered 4-tuple T: alternating sign * reorientation sign * variable"""
        return perm_parity(T) * (-1 if len(set(T) & set(N)) % 2 else 1) * self.x(T)
    # five-term relation: the signs (-1)^i chi(Q minus q_i), Q increasing, are not all equal
    def R(self, Q):
        Q = tuple(sorted(Q))
        if Q in self.seenR: return
        self.seenR.add(Q)
        L = [(1 if i % 2 == 0 else -1) * self.br(Q[:i] + Q[i+1:]) for i in range(5)]
        self.hard.append(list(L)); self.hard.append([-l for l in L])
    # three-term GP from the general sum: alpha = (s1, s2, a), beta = (s1, s2, b, c, d): sum_k (-1)^k chi(alpha, beta_k) chi(beta minus beta_k) = 0
    def GP(self, six, pair):
        key = (tuple(sorted(six)), tuple(sorted(pair)))
        if key in self.seenGP: return
        self.seenGP.add(key)
        s = tuple(sorted(pair)); rest = sorted(set(six) - set(pair)); a = rest[0]; alpha = s + (a,); beta = s + tuple(rest[1:])
        terms = []
        for k in range(5):
            if beta[k] in alpha: continue
            sg = 1 if k % 2 == 0 else -1
            terms.append((sg, self.br(alpha + (beta[k],)), self.br(beta[:k] + beta[k+1:])))
        assert len(terms) == 3
        # forbid: all three products sg*l1*l2 equal (+ or -)
        for common in (1, -1):
            for signs in itertools.product((1, -1), repeat=3):          # value of l1 in each term; l2 is then forced
                cl = []
                for (sg, l1, l2), v1 in zip(terms, signs):
                    v2 = common * sg * v1                                  # sg*v1*v2 = common
                    cl += [-v1 * l1, -v2 * l2]
                self.hard.append(cl)
    def family_T(self, U, drop=()):
        """T(U) minus (R) on 5-sets meeting `drop`  (drop empty: T(U); drop = D: T''(U; D))"""
        V = self.V; U = set(U); F = set()
        for u in U: F |= {(u-1) % V, u, (u+1) % V}
        for j in range(V):
            W = sorted(F | {j, (j+1) % V})
            for Q in itertools.combinations(W, 5):
                if set(Q) & U and not set(Q) & set(drop): self.R(Q)
            for six in itertools.combinations(W, 6):
                for pr in itertools.combinations(six, 2):
                    if set(pr) & U: self.GP(six, pr)
        return F
    def family_Tprime(self, A):
        V = self.V; A = set(A); F = set()
        for u in A: F |= {(u-1) % V, u, (u+1) % V}
        for Q in itertools.combinations(sorted(F), 5):
            if set(Q) & A: self.R(Q)
        for j in range(V):
            W = sorted(F | {j, (j+1) % V})
            for six in itertools.combinations(W, 6):
                for pr in itertools.combinations(six, 2):
                    if set(pr) & A: self.GP(six, pr)
        return F

def slot_edges(V, u): return [(u + i) % V for i in range(2, V - 2)]       # edges (j, j+1) avoiding u-1, u, u+1
def slot_tuples(V, u, j):
    m = lambda z: z % V
    return ((m(u-1), u, m(j), m(j+1)), (m(u+1), u, m(j), m(j+1)), (m(u-1), u, m(u+1), m(j)), (m(u-1), u, m(u+1), m(j+1)))
SLOT_PATTERN = (1, -1, 1, -1)                                                # +1 iff g>0, h<0, r0>0, r1<0; -1 iff all reversed

def eval_S(V, order, chi, extra=()):
    """explicit evaluation of S for chi: dict frozenset -> +-1; twists N_u = extra + points of order before u"""
    S = 0
    for i, u in enumerate(order):
        N = set(extra) | set(order[:i])
        for j in slot_edges(V, u):
            vals = []
            for T in slot_tuples(V, u, j):
                vals.append(perm_parity(T) * (-1 if len(set(T) & N) % 2 else 1) * chi[frozenset(T)])
            if tuple(vals) == SLOT_PATTERN: S += 1
            elif tuple(-v for v in vals) == SLOT_PATTERN: S -= 1
    return S

def add_slots(E, order, extra=(), which=None):
    """returns list of (p, m) literal pairs with defining clauses added; `which` restricts to some fans"""
    out = []
    for i, u in enumerate(order):
        if which is not None and u not in which: continue
        N = set(extra) | set(order[:i])
        for j in slot_edges(E.V, u):
            lits = [s * E.br(T, N) for s, T in zip(SLOT_PATTERN, slot_tuples(E.V, u, j))]
            p, m = E.new(), E.new()
            for a in lits: E.hard.append([-p, a]); E.hard.append([-m, -a])
            E.hard.append([p] + [-a for a in lits]); E.hard.append([m] + lits)
            out.append((p, m))
    return out

def maximise(E, slots, solver='g4'):
    """max of sum(p - m) by RC2; returns (max, chi as dict over the encoder's 4-sets) or (None, None) if the hard clauses are UNSAT"""
    w = WCNF()
    for c in E.hard: w.append(c)
    for p, m in slots: w.append([p], weight=1); w.append([-m], weight=1)
    w.nv = max(w.nv, E.nv)
    with RC2(w, solver=solver) as r:
        mdl = r.compute()
        if mdl is None: return None, None
        cost = r.cost
    pos = set(l for l in mdl if l > 0)
    chi = {S: (1 if v in pos else -1) for S, v in E.vid.items()}
    return len(slots) - cost, chi                                         # satisfied softs = 2n - cost = n + S

def maximise2(E, slots, solver='cadical153', start=None):
    """same maximum by a descending search on a totalizer over the NEGATED slot literals (count = n - S <= n - K), default solver CaDiCaL 1.5.3"""
    from pysat.card import ITotalizer
    neg = [l for p, m in slots for l in (-p, m)]; n = len(slots)
    tot = ITotalizer(lits=neg, ubound=len(neg), top_id=E.nv)
    with Solver(name=solver, bootstrap_with=E.hard + tot.cnf.clauses) as S:
        if not S.solve(): return None, None
        K = n if start is None else min(start, n)
        while True:
            k = n - K                                                     # need count <= n - K
            if k >= len(neg) or S.solve(assumptions=[-tot.rhs[k]]): break
            K -= 1
        if k >= len(neg): S.solve()
        pos = set(l for l in S.get_model() if l > 0)
    chi = {S_: (1 if v in pos else -1) for S_, v in E.vid.items()}
    return K, chi

def satisfies(E, chi_full):
    """does chi (dict over ALL needed 4-sets) satisfy every relation clause of E (no slot clauses must be present)"""
    val = {v: chi_full[S] for S, v in E.vid.items()}
    return all(any((val[abs(l)] > 0) == (l > 0) for l in c) for c in E.hard)
