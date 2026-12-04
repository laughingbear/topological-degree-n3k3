# ref.py -- referee's independent encoder for the cold review of "Theorem G1" (2026-12-04).
# Written from the STATEMENT only (definitions in the header comment of tp.py and sections 1-2 of the note); shares no code with
# tp.py / chaingen.py.  Differences in construction (on purpose):
#   * bracket literal by explicit sorting with swap counting; variables keyed by frozenset
#   * GP relations through cached product variables (Tseitin XNOR) + a not-all-equal on three of them (tp.py: 16 blocking clauses)
#   * cardinality: own full-equivalence sequential counter on POSITIVE literals (tp/chaingen: pysat ITotalizer on negated literals)
#   * solvers: CryptoMiniSat (pycryptosat) and MiniSat 2.2 / Lingeling via pysat (proof used CaDiCaL 1.9.5 and Glucose 4)
#   * a pure-Python semantic evaluator (no SAT) used to validate every model the solver returns and to test the CNF on random points
import itertools

U_DEFAULT = (0, 1, 3, 4)


def sort_sign(t):
    """sorted tuple and the parity (+1/-1) of the permutation sorting t (selection sort, counting swaps)."""
    t = list(t); s = 1
    for i in range(len(t)):
        k = min(range(i, len(t)), key=lambda a: t[a])
        if k != i:
            t[i], t[k] = t[k], t[i]; s = -s
    assert len(set(t)) == len(t)
    return tuple(t), s


def fixed_points(V, order):
    F = set()
    for u in order:
        F |= {(u - 1) % V, u, (u + 1) % V}
    return F


def fan_edges(V, u):
    return [(u + i) % V for i in range(2, V - 2)]          # j = u+2 .. u-3


def slot_tuples(V, u, j):
    a, c = (u - 1) % V, (u + 1) % V; j0, j1 = j % V, (j + 1) % V
    return ((a, u, j0, j1), (c, u, j0, j1), (a, u, c, j0), (a, u, c, j1))     # g, h, r0, r1


# ---------------------------------------------------------------- pure semantics (no SAT)
class Sem:
    """chi: dict sorted 4-tuple -> +1/-1.  Everything evaluated directly from the definitions."""
    def __init__(self, V, order, chi):
        self.V, self.order, self.U, self.chi = V, tuple(order), set(order), chi
    def val(self, t):
        k, s = sort_sign(t); return s * self.chi[k]
    def tw(self, u, t):
        N = set(self.order[:self.order.index(u)]); return (-1) ** len(set(t) & N) * self.val(t)
    def R_ok(self, Q):
        Q = tuple(sorted(Q)); v = [(-1) ** i * self.val(Q[:i] + Q[i + 1:]) for i in range(5)]
        return not (all(x == 1 for x in v) or all(x == -1 for x in v))
    def GP_ok(self, six, pair):
        s = tuple(sorted(pair)); a, b, c, d = sorted(x for x in six if x not in pair)
        e = (self.val(s + (a, b)) * self.val(s + (c, d)), -self.val(s + (a, c)) * self.val(s + (b, d)), self.val(s + (a, d)) * self.val(s + (b, c)))
        return not (e[0] == e[1] == e[2])
    def rel_ok(self, P):
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if set(Q) & self.U and not self.R_ok(Q): return False
        for six in itertools.combinations(P, 6):
            for pr in itertools.combinations(six, 2):
                if set(pr) & self.U and not self.GP_ok(six, pr): return False
        return True
    def slot(self, u, j):
        g, h, r0, r1 = [self.tw(u, t) for t in slot_tuples(self.V, u, j)]
        if (g, h, r0, r1) == (1, -1, 1, -1): return 1
        if (g, h, r0, r1) == (-1, 1, -1, 1): return -1
        return 0


# ---------------------------------------------------------------- CNF
class Inst:
    def __init__(self, V, order=U_DEFAULT):
        self.V, self.order, self.U = V, tuple(order), set(order)
        self.F = fixed_points(V, order)
        self.n = 0; self.cnf = []; self.bv = {}; self.prod = {}; self.done5 = set(); self.done6 = set(); self.sl = {}
    def fresh(self):
        self.n += 1; return self.n
    def br(self, t):
        k, s = sort_sign(t); key = frozenset(k)
        if key not in self.bv: self.bv[key] = self.fresh()
        return s * self.bv[key]
    def tw(self, u, t):
        N = set(self.order[:self.order.index(u)])
        return self.br(t) if len(set(t) & N) % 2 == 0 else -self.br(t)
    def xnor(self, x, y):
        """variable e with e <-> (x == y), cached (sign-normalised)."""
        s = 1
        if x < 0: x, s = -x, -s
        if y < 0: y, s = -y, -s
        key = (min(x, y), max(x, y))
        if key not in self.prod:
            e = self.fresh(); self.prod[key] = e
            self.cnf += [[-e, -x, y], [-e, x, -y], [e, x, y], [e, -x, -y]]
        return s * self.prod[key]
    def add_R(self, Q):
        Q = tuple(sorted(Q))
        if Q in self.done5: return
        self.done5.add(Q)
        L = [self.br(Q[:i] + Q[i + 1:]) * (1 if i % 2 == 0 else -1) for i in range(5)]
        self.cnf.append(L); self.cnf.append([-x for x in L])
    def add_GP(self, six, pair):
        key = (tuple(sorted(six)), tuple(sorted(pair)))
        if key in self.done6: return
        self.done6.add(key)
        s = tuple(sorted(pair)); a, b, c, d = sorted(x for x in six if x not in pair)
        e1 = self.xnor(self.br(s + (a, b)), self.br(s + (c, d)))
        e2 = -self.xnor(self.br(s + (a, c)), self.br(s + (b, d)))
        e3 = self.xnor(self.br(s + (a, d)), self.br(s + (b, c)))
        self.cnf.append([e1, e2, e3]); self.cnf.append([-e1, -e2, -e3])
    def relations(self, P):
        """all kept relations inside the point set P: (R) on 5-sets meeting U; GP on (6-set, pair) with the pair meeting U."""
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if set(Q) & self.U: self.add_R(Q)
        for six in itertools.combinations(P, 6):
            for pr in itertools.combinations(six, 2):
                if set(pr) & self.U: self.add_GP(six, pr)
    def slot(self, u, j):
        j %= self.V
        if (u, j) not in self.sl:
            assert j in fan_edges(self.V, u)
            g, h, r0, r1 = [self.tw(u, t) for t in slot_tuples(self.V, u, j)]
            A = [g, -h, r0, -r1]; p = self.fresh(); m = self.fresh()
            self.cnf += [[-p, a] for a in A] + [[p] + [-a for a in A]]
            self.cnf += [[-m, -a] for a in A] + [[m] + A]
            self.sl[(u, j)] = (p, m)
        return self.sl[(u, j)]
    def counter(self, slots):
        """own sequential counter with full equivalences.  Returns ge(w): assumption list for 'sum of slot values >= w'
        (None if impossible, [] if trivial) and le(w) for 'sum <= w'.  value sum = #true(p, not m) - nslots."""
        xs = [l for (p, m) in slots for l in (p, -m)]; n = len(xs); ns = len(slots)
        prev = {0: None}                       # prev[k] = var for 'at least k among first i'; k = 0 is constant true
        for i, x in enumerate(xs, 1):
            cur = {0: None}
            for k in range(1, i + 1):
                c = self.fresh(); a = prev.get(k); b = prev.get(k - 1) if k - 1 > 0 else 'T'
                if k - 1 > i - 1: b = 'F'
                # c <-> a  or  (x and b);  a absent (k > i-1) means false
                if b == 'T':
                    if a is None: self.cnf += [[-c, x], [c, -x]]
                    else: self.cnf += [[-c, a, x], [c, -a], [c, -x]]
                else:
                    if a is None: self.cnf += [[-c, x], [-c, b], [c, -x, -b]]
                    else: self.cnf += [[-c, a, x], [-c, a, b], [c, -a], [c, -x, -b]]
                cur[k] = c
            prev = cur
        out = prev
        def ge(w):
            k = w + ns
            if k <= 0: return []
            if k > n: return None
            return [out[k]]
        def le(w):
            k = w + ns + 1
            if k > n: return []
            if k <= 0: return None
            return [-out[k]]
        return ge, le
    def chi_of(self, model):
        return {tuple(sorted(k)): (1 if model[v] else -1) for k, v in self.bv.items()}


def T7(V, order=U_DEFAULT):
    """the full transfer instance: relations inside F + {j, j+1} for every j; every slot of every fan."""
    I = Inst(V, order)
    for j in range(V): I.relations(I.F | {j, (j + 1) % V})
    slots = {(u, j): I.slot(u, j) for u in order for j in fan_edges(V, u)}
    return I, slots


# ---------------------------------------------------------------- solvers
class CMS:
    name = 'cryptominisat5'
    def __init__(self, cnf):
        import pycryptosat
        self.S = pycryptosat.Solver(threads=1); self.S.add_clauses(cnf); self.model = None
    def add(self, c): self.S.add_clause(c)
    def solve(self, assume=()):
        sat, m = self.S.solve(list(assume)); self.model = m; return bool(sat)
    def close(self): pass


class PS:
    def __init__(self, cnf, name='minisat22'):
        from pysat.solvers import Solver
        self.name = name; self.S = Solver(name=name, bootstrap_with=cnf); self.model = None
    def add(self, c): self.S.add_clause(c)
    def solve(self, assume=()):
        r = self.S.solve(assumptions=list(assume))
        if r:
            mm = self.S.get_model(); self.model = [None] + [l > 0 for l in mm]
        return r
    def close(self): self.S.delete()


def make(cnf, name):
    return CMS(cnf) if name in ('cms', 'cryptominisat5') else PS(cnf, name)
