# ref_core.py -- referee's INDEPENDENT encoder for the cold review of Theorems B3/B4 (2026-12-04).
# Written from the prompt's description + the conventions stated in the header of tp.py; shares no code with the bundle.
# Design differences from tp.py / chaingen2.py (on purpose):
#   * every relation is a Python PREDICATE on +-1 values; CNF clauses are produced by truth-table expansion of the predicate
#     (so the same predicate drives solver-free brute force and the SAT encoding);
#   * slots are encoded by truth table of the slot VALUE function (not by hand-written clauses);
#   * cardinality = my own two-sided unary totalizer (no pysat.card);
#   * solvers: CryptoMiniSat (pycryptosat) by default, MiniSat 2.2 as a second opinion.
import itertools

def perm_sign(T):
    T = list(T); s = 1
    for a in range(len(T)):
        for b in range(a + 1, len(T)):
            assert T[a] != T[b]
            if T[a] > T[b]: s = -s
    return s

class Inst:
    def __init__(self, V, order):
        self.V = V; self.order = tuple(order); self.U = set(order)
        self.before = {u: set(self.order[:i]) for i, u in enumerate(self.order)}
        self.ids = {}; self.n = 0; self.clauses = []; self.preds = []; self.done5 = set(); self.done6 = set(); self.slotv = {}
    def fresh(self): self.n += 1; return self.n
    def bvar(self, S):
        k = tuple(sorted(S)); assert len(set(k)) == 4
        if k not in self.ids: self.ids[k] = self.fresh()
        return self.ids[k]
    def br(self, T, twist=()):
        """alternating bracket chi^N(T) as (variable, sign): value = sign * x_var."""
        return (self.bvar(T), perm_sign(T) * (-1) ** len(set(T) & set(twist)))
    def constrain(self, terms, pred):
        """terms: list of (var, sign); pred: function of the tuple of term VALUES (+-1) -> bool. Clauses by truth table."""
        vs = sorted({v for v, _ in terms}); self.preds.append((terms, pred))
        for bits in itertools.product((1, -1), repeat=len(vs)):
            val = dict(zip(vs, bits))
            if not pred(tuple(val[v] * s for v, s in terms)):
                self.clauses.append([-v * val[v] for v in vs])
    # ---- relations -------------------------------------------------------------------------------------------------
    def rel_R(self, Q):
        Q = tuple(sorted(Q)); assert len(Q) == 5
        terms = [self.br(Q[:i] + Q[i + 1:]) for i in range(5)]
        self.constrain(terms, lambda x: len({(-1) ** i * x[i] for i in range(5)}) == 2)
    def rel_GP(self, six, pair):
        s = tuple(sorted(pair)); a, b, c, d = sorted(k for k in six if k not in s)
        terms = [self.br(s + p) for p in ((a, b), (c, d), (a, c), (b, d), (a, d), (b, c))]
        # [sab][scd] - [sac][sbd] + [sad][sbc] = 0 must be sign-consistent: the three signed terms are not all equal
        self.constrain(terms, lambda x: len({x[0] * x[1], -x[2] * x[3], x[4] * x[5]}) == 2)
    def relations(self, P):
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if Q in self.done5 or not (set(Q) & self.U): continue
            self.done5.add(Q); self.rel_R(Q)
        for six in itertools.combinations(P, 6):
            if six in self.done6: continue
            self.done6.add(six)
            for pr in itertools.combinations(six, 2):
                if set(pr) & self.U: self.rel_GP(six, pr)
    # ---- slots -----------------------------------------------------------------------------------------------------
    def slot_terms(self, u, j):
        V = self.V; m = lambda x: x % V; N = self.before[u]
        return [self.br((m(u - 1), u, m(j), m(j + 1)), N), self.br((m(u + 1), u, m(j), m(j + 1)), N),
                self.br((m(u - 1), u, m(u + 1), m(j)), N), self.br((m(u - 1), u, m(u + 1), m(j + 1)), N)]
    @staticmethod
    def slot_value(x):
        g, h, r0, r1 = x
        if (g, h, r0, r1) == (1, -1, 1, -1): return 1
        if (g, h, r0, r1) == (-1, 1, -1, 1): return -1
        return 0
    def slot(self, u, j):
        key = (u, j % self.V)
        if key in self.slotv: return self.slotv[key]
        terms = self.slot_terms(u, j); p, m = self.fresh(), self.fresh()
        vs = sorted({v for v, _ in terms})
        for bits in itertools.product((1, -1), repeat=len(vs)):
            val = dict(zip(vs, bits)); w = self.slot_value(tuple(val[v] * s for v, s in terms))
            pre = [-v * val[v] for v in vs]
            self.clauses.append(pre + [p if w == 1 else -p]); self.clauses.append(pre + [m if w == -1 else -m])
        self.slotv[key] = (p, m, terms); return self.slotv[key]
    def slot_edges(self, u): return [(u + i) % self.V for i in range(2, self.V - 2)]
    def all_slots(self): return [(u, j) for u in self.order for j in self.slot_edges(u)]

def fixed_block(V, order):
    F = set()
    for u in order: F |= {(u - 1) % V, u, (u + 1) % V}
    return sorted(F)

def transfer(V, order):
    I = Inst(V, order); F = set(fixed_block(V, order))
    for j in range(V): I.relations(F | {j, (j + 1) % V})
    return I

# ---- my own totalizer: outputs o[k] (k = 1..n) with o[k] <=> at least k inputs true (both directions) ---------------
def totalizer(I, lits):
    def build(ls):
        if len(ls) == 1: return [ls[0]]
        h = len(ls) // 2; A = build(ls[:h]); B = build(ls[h:]); C = [I.fresh() for _ in range(len(ls))]
        for i in range(len(A) + 1):
            for j in range(len(B) + 1):
                if i + j >= 1:                                   # a_i & b_j -> c_{i+j}
                    I.clauses.append(([-A[i - 1]] if i else []) + ([-B[j - 1]] if j else []) + [C[i + j - 1]])
                if i + j + 1 <= len(ls):                          # c_{i+j+1} -> a_{i+1} | b_{j+1}
                    I.clauses.append([-C[i + j]] + ([A[i]] if i < len(A) else []) + ([B[j]] if j < len(B) else []))
        return C
    return build(list(lits)) if lits else []

class Weight:
    """sum of slot values over a list of (p, m, terms) slots; lits p and -m, count = ns + weight."""
    def __init__(self, I, slots):
        self.ns = len(slots); self.out = totalizer(I, [l for (p, m, _) in slots for l in (p, -m)]); self.slots = slots
    def ge(self, w):                       # assumptions for weight >= w ; None = impossible
        k = self.ns + w
        if k <= 0: return []
        if k > 2 * self.ns: return None
        return [self.out[k - 1]]
    def le(self, w):
        k = self.ns + w + 1
        if k > 2 * self.ns: return []
        if k <= 0: return None
        return [-self.out[k - 1]]
    def value(self, model): return sum((1 if model[p] else 0) - (1 if model[m] else 0) for (p, m, _) in self.slots)

class Sat:
    def __init__(self, clauses, nvars, backend='cms'):
        self.backend = backend
        if backend == 'cms':
            import pycryptosat; self.S = pycryptosat.Solver(); self.S.add_clauses(clauses)
        else:
            from pysat.solvers import Solver; self.S = Solver(name=backend, bootstrap_with=clauses)
        self.n = nvars
    def solve(self, assumptions=()):
        """returns None if UNSAT else model as list indexed by var (True/False)."""
        if self.backend == 'cms':
            ok, mdl = self.S.solve(list(assumptions)); return list(mdl) if ok else None
        if not self.S.solve(assumptions=list(assumptions)): return None
        mm = self.S.get_model(); out = [None] * (self.n + 1)
        for l in mm:
            if abs(l) <= self.n: out[abs(l)] = l > 0
        return out
    def add(self, cl):
        if self.backend == 'cms': self.S.add_clause(cl)
        else: self.S.add_clause(cl)

def maxweight(S, W, assume):
    """exact max of weight W under assumptions; None if infeasible. Ascending: every SAT answer is a witness."""
    mdl = S.solve(assume)
    if mdl is None: return None
    best = W.value(mdl)
    while True:
        a = W.ge(best + 1)
        if a is None: return best
        mdl = S.solve(list(assume) + a)
        if mdl is None: return best
        w = W.value(mdl); assert w >= best + 1; best = w
