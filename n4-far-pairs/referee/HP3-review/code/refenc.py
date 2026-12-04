
# refenc.py -- referee encoder for the HP3 cold review (2026-12-03). Written from CLAIMS section 0 of
# topdeg-theoremL-CLAIMS-for-review-2026-12-03.md; shares no code with the bundle's rad.py.
#   sign function chi on 4-subsets; chi(T) for an ordered tuple = sign(sorting permutation) * chi(sorted T)
#   twist chi^N(T) = chi(T) * (-1)^{|T & N|}
#   (R) on a 5-set, GP on (six-set, pair), fan slots with side +1.
# Encoder (class Ref) and evaluator (functions ev_*) use different sign routines on purpose.
import itertools

def perm_sign_cycles(T):
    order = sorted(range(len(T)), key=lambda i: T[i]); seen = [False]*len(T); s = 1
    for i in range(len(T)):
        if not seen[i]:
            L = 0; k = i
            while not seen[k]: seen[k] = True; k = order[k]; L += 1
            if L % 2 == 0: s = -s
    return s

def perm_sign_inv(T):
    return -1 if sum(1 for a in range(len(T)) for b in range(a+1, len(T)) if T[a] > T[b]) % 2 else 1

def facet_tuple(V, e1, e2):
    """ordered facet tuple (i, i+1, j, j+1) with i < j for the two edges starting at e1, e2 (mod V)"""
    i, j = min(e1 % V, e2 % V), max(e1 % V, e2 % V)
    return (i, (i+1) % V, j, (j+1) % V)

def slot_tuples(V, u, j):
    """g and the three substituted tuples for slot j (edge (j, j+1)) of the fan of u, side +1"""
    g = facet_tuple(V, (u-1) % V, j % V)
    assert set(g) == {(u-1) % V, u % V, j % V, (j+1) % V} and len(set(g)) == 4
    subs = [tuple(((u+1) % V) if k == t else g[k] for k in range(4)) for t in range(4) if g[t] != u % V]
    return g, subs

def fan_slots(V, u): return [(u+i) % V for i in range(2, V-2)]      # j = u+2 .. u-3

class Ref:
    def __init__(self, V):
        self.V = V; self.idx = {S: i+1 for i, S in enumerate(itertools.combinations(range(V), 4))}
        self.nbr = len(self.idx); self.nv = self.nbr; self.cl = []; self.aux = {}
    def new(self): self.nv += 1; return self.nv
    def lit(self, T, N=()):
        assert len(set(T)) == 4
        s = perm_sign_cycles(T) * (-1) ** len(set(T) & set(N))
        return s * self.idx[tuple(sorted(T))]
    def R_clauses(self, Q):
        Q = tuple(sorted(Q)); L = [(-1) ** i * self.lit(Q[:i] + Q[i+1:]) for i in range(5)]
        return [L, [-l for l in L]]                      # not all five equal
    def GP_clauses(self, six, pair):
        s = tuple(sorted(pair)); a, b, c, d = sorted(k for k in six if k not in s)
        X = [self.lit(s+(a, b)), self.lit(s+(c, d)), self.lit(s+(a, c)), self.lit(s+(b, d)), self.lit(s+(a, d)), self.lit(s+(b, c))]
        out = []
        for v in itertools.product((1, -1), repeat=6):   # v = values of the six brackets
            if v[0]*v[1] == -v[2]*v[3] == v[4]*v[5]:     # the three terms all equal: forbidden
                out.append([-vi * x for vi, x in zip(v, X)])
        return out
    def add(self, clauses, sel=None):
        if sel is None: self.cl += clauses
        else: self.cl += [c + [-sel] for c in clauses]
    def add_R(self, Q, sel=None): self.add(self.R_clauses(Q), sel)
    def add_GP6(self, six, sel=None):
        for pr in itertools.combinations(sorted(six), 2): self.add(self.GP_clauses(six, pr), sel)
    def slot(self, u, N, j, full=False):
        """(p, m): p true only if value = +1; m forced true if value = -1 (half definitions; full=True: equivalences)"""
        key = (u % self.V, tuple(sorted(N)), j % self.V)
        if key in self.aux and (self.aux[key][2] or not full): return self.aux[key][:2]
        g, subs = slot_tuples(self.V, u, j); lg = self.lit(g, N); S = [self.lit(t, N) for t in subs]
        if key in self.aux: p, m, _ = self.aux[key]
        else:
            p = self.new(); m = self.new()
            self.cl += [[-p, lg]] + [[-p, -s] for s in S] + [[m, lg] + [-s for s in S]]
        if full: self.cl += [[p, -lg] + S] + [[-m, -lg]] + [[-m, s] for s in S]
        self.aux[key] = (p, m, full); return p, m
    def count_lits(self, terms, full=False):
        L = []
        for (u, N, j) in terms: p, m = self.slot(u, N, j, full); L += [p, -m]
        return L, len(terms)                             # sum of values = (#true lits) - n

# ---------------- evaluator (no solver) ----------------
def chi_from_model(V, model):
    ms = set(l for l in model if l > 0)
    return {S: (1 if i+1 in ms else -1) for i, S in enumerate(itertools.combinations(range(V), 4))}
def ev_br(chi, T, N=()):
    return perm_sign_inv(T) * chi[tuple(sorted(T))] * (-1 if len(set(T) & set(N)) % 2 else 1)
def ev_slot(chi, V, u, N, j):
    g, subs = slot_tuples(V, u, j); lg = ev_br(chi, g, N); S = [ev_br(chi, t, N) for t in subs]
    if lg == 1 and all(s == -1 for s in S): return 1
    if lg == -1 and all(s == 1 for s in S): return -1
    return 0
def ev_w(chi, V, u, N): return sum(ev_slot(chi, V, u, N, j) for j in fan_slots(V, u))
def ev_order(chi, V, order): return sum(ev_w(chi, V, order[i], order[:i]) for i in range(len(order)))
def ev_R(chi, Q):
    Q = tuple(sorted(Q)); s = [(-1) ** i * chi[Q[:i] + Q[i+1:]] for i in range(5)]; return not (len(set(s)) == 1)
def ev_GP(chi, six, pair):
    s = tuple(sorted(pair)); a, b, c, d = sorted(k for k in six if k not in s); B = lambda *t: ev_br(chi, s + t)
    t = (B(a, b)*B(c, d), -B(a, c)*B(b, d), B(a, d)*B(b, c)); return not (t[0] == t[1] == t[2])
def violations(chi, pts):
    nR = sum(1 for Q in itertools.combinations(sorted(pts), 5) if not ev_R(chi, Q))
    nG = sum(1 for six in itertools.combinations(sorted(pts), 6) for pr in itertools.combinations(six, 2) if not ev_GP(chi, six, pr))
    return nR, nG
def block_orderings(pairs):
    out = []
    for perm in itertools.permutations(pairs):
        for inner in itertools.product(*[(p, p[::-1]) for p in perm]): out.append(tuple(x for p in inner for x in p))
    return out
