
# ref2.py -- referee encoder for the TP3 cold review (2026-12-03). Written from CLAIMS section 0 only.
# Design: every CNF block is generated from a TRUTH TABLE of the solver-free evaluator below (no literal-sign algebra).
import itertools
from pysat.solvers import Solver
NEG = -10**6
def perm_sign(T):
    T = list(T); s = 1
    for i in range(len(T)):
        k = min(range(i, len(T)), key=lambda t: T[t])
        if k != i: T[i], T[k] = T[k], T[i]; s = -s
    return s
def br(chi, T, N=()):                       # chi^N of an ordered tuple
    assert len(set(T)) == 4
    return perm_sign(T) * chi[tuple(sorted(T))] * (-1) ** len(set(T) & set(N))
def facet(V, e1, e2):
    i, j = sorted((e1 % V, e2 % V)); return (i, (i+1) % V, j, (j+1) % V)
def slot_tuples(V, u, j):
    g = facet(V, (u-1) % V, j % V); assert set(g) == {(u-1) % V, u, j % V, (j+1) % V} and len(set(g)) == 4
    return g, [tuple((u+1) % V if k == t else g[k] for k in range(4)) for t in range(4) if g[t] != u]
def slot_value(chi, V, u, N, j):
    g, subs = slot_tuples(V, u, j); lg = br(chi, g, N); S = [br(chi, t, N) for t in subs]
    if lg == 1 and all(s == -1 for s in S): return 1
    if lg == -1 and all(s == 1 for s in S): return -1
    return 0
def fan_slots(V, u): return [(u + i) % V for i in range(2, V - 2)]            # j = u+2 .. u-3
def R_ok(chi, Q):
    Q = tuple(sorted(Q)); s = {(-1) ** i * chi[Q[:i] + Q[i+1:]] for i in range(5)}; return len(s) > 1
def GP_ok(chi, six, pair):
    s = tuple(sorted(pair)); a, b, c, d = sorted(k for k in six if k not in s); B = lambda p, q: br(chi, s + (p, q))
    return len({B(a, b) * B(c, d), -B(a, c) * B(b, d), B(a, d) * B(b, c)}) > 1
def order_sum(chi, V, order): return sum(slot_value(chi, V, u, order[:i], j) for i, u in enumerate(order) for j in fan_slots(V, u))
def fixedset(V, U): return sorted({(u + d) % V for u in U for d in (-1, 0, 1)})
def t8_relations(V, U):
    """list of ('R',Q) and ('GP',six,pair): the transfer family, inside F + {j,j+1} for some j"""
    F = set(fixedset(V, U)); out = set()
    for j in range(V):
        P = sorted(F | {j, (j+1) % V})
        for Q in itertools.combinations(P, 5):
            if set(Q) & set(U): out.add(('R', Q))
        for six in itertools.combinations(P, 6):
            for pr in itertools.combinations(six, 2):
                if set(pr) & set(U): out.add(('GP', six, pr))
    return out
def rel_ok(chi, r): return R_ok(chi, r[1]) if r[0] == 'R' else GP_ok(chi, r[1], r[2])

class Enc:
    def __init__(self): self.vid = {}; self.nv = 0; self.cl = []; self.done = set()
    def new(self): self.nv += 1; return self.nv
    def v(self, S):
        S = tuple(sorted(S)); assert len(set(S)) == 4
        if S not in self.vid: self.vid[S] = self.new()
        return self.vid[S]
    def table(self, sets, fn):
        """for every assignment of the brackets in `sets` call fn(chi) -> list of extra literals forming a clause, or None"""
        sets = sorted(set(tuple(sorted(S)) for S in sets)); vs = [self.v(S) for S in sets]
        for vals in itertools.product((1, -1), repeat=len(sets)):
            extra = fn(dict(zip(sets, vals)))
            if extra is None: continue
            neg = [-x if val == 1 else x for x, val in zip(vs, vals)]
            for e in extra: self.cl.append(neg + e)
    def add_rel(self, r):
        if r in self.done: return
        self.done.add(r)
        if r[0] == 'R':
            Q = tuple(sorted(r[1])); self.table([Q[:i] + Q[i+1:] for i in range(5)], lambda chi: None if R_ok(chi, Q) else [[]])
        else:
            six, pr = r[1], r[2]; s = tuple(sorted(pr)); rest = [k for k in six if k not in s]
            self.table([s + p for p in itertools.combinations(rest, 2)], lambda chi: None if GP_ok(chi, six, pr) else [[]])
    def relations(self, P, U):
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if set(Q) & set(U): self.add_rel(('R', Q))
        for six in itertools.combinations(P, 6):
            for pr in itertools.combinations(six, 2):
                if set(pr) & set(U): self.add_rel(('GP', six, pr))
    def slot(self, V, u, N, j):
        g, subs = slot_tuples(V, u, j); p, m = self.new(), self.new()
        def fn(chi):
            val = slot_value(chi, V, u, N, j); return [[p if val == 1 else -p], [m if val == -1 else -m]]
        self.table([g] + subs, fn); return p, m
    def counter(self, lits):
        """out[k] (k=1..n): assuming out[k] forces at least k of lits true; any assignment with >=k true extends."""
        n = len(lits); prev = [None] * (n + 1)
        for i, x in enumerate(lits, 1):
            cur = [None] * (n + 1)
            for k in range(1, i + 1):
                s = self.new(); A = [prev[k]] if prev[k] else []
                self.cl.append([-s, x] + A)
                if k >= 2: self.cl.append([-s] + A + ([prev[k-1]] if prev[k-1] else []))
                cur[k] = s
            prev = cur
        return prev

NAMES = ('ym', 'y', 'x', 'xp', 'zm', 'z', 'w', 'wp')
def lab(V, z): return dict(ym=V-1, y=0, x=1, xp=2, zm=z-1, z=z, w=z+1, wp=z+2)
def edge_fans(V, U, e): return [u for u in U if e % V in fan_slots(V, u)]

class Model:
    """points F8 + free; all T8 relations inside; the slots of the given edges; weight = sum of slot values."""
    def __init__(self, V, z, free, edges, solver='glucose4', allrel=False):
        self.V, self.z = V, z; U = self.U = (0, 1, z, z+1); E = self.E = Enc(); F = set(fixedset(V, U)); assert len(F) == 8
        if allrel:
            for r in t8_relations(V, U): E.add_rel(r)
        else:
            E.relations(F, U); E.relations(F | set(free), U)
        self.terms = [(u, U[:U.index(u)], e % V) for e in edges for u in edge_fans(V, U, e)]
        self.pm = [E.slot(V, u, N, j) for (u, N, j) in self.terms]; self.ns = len(self.pm)
        lits = [l for (p, m) in self.pm for l in (p, -m)]; self.out = E.counter(lits); self.L = lab(V, z)
        self.S = Solver(name=solver, bootstrap_with=E.cl)
    def fv(self, four): return self.E.v([self.L[a] for a in four])
    def cube(self, cube): return [self.fv(f) * s for f, s in cube]
    def state(self, bits, p, q):
        key = (tuple(map(tuple, bits)), p)
        if key not in self.__dict__.setdefault('_sc', {}): self._sc[key] = [self.E.v([self.L[a] for a in b] + [p]) for b in bits]
        return [x if (q >> i) & 1 else -x for i, x in enumerate(self._sc[key])]
    def weight(self, model): return sum((model[p-1] > 0) - (model[m-1] > 0) for p, m in self.pm)
    def atleast(self, w): return [self.out[w + self.ns]] if w + self.ns >= 1 else []
    def maxw(self, assume):
        if not self.S.solve(assumptions=assume): return NEG
        w = self.weight(self.S.get_model())
        while w < self.ns and self.S.solve(assumptions=assume + self.atleast(w + 1)):
            w2 = self.weight(self.S.get_model()); assert w2 > w; w = w2
        return w
    def chi(self):
        mdl = self.S.get_model(); return {S: (1 if mdl[v-1] > 0 else -1) for S, v in self.E.vid.items()}
def arc_points(V, z, arc): return list(range(3, z-1)) if arc == 1 else list(range(z+3, V-1))
def arc_edges(V, z, arc): return list(range(2, z-1)) if arc == 1 else list(range(z+2, V-1))
FIXE = lambda V, z: [V-1, 0, 1, z-1, z, z+1]
def tables(V, z, arc, bits, cube=(), step=1, solver='glucose4'):
    pts = arc_points(V, z, arc); ed = arc_edges(V, z, arc); nb = 1 << len(bits); out = {}
    for key, p, e in (('L', pts[0], ed[0]), ('R', pts[-1], ed[-1])):
        M = Model(V, z, (p,), [e], solver); ca = M.cube(cube); out[key] = [M.maxw(ca + M.state(bits, p, q)) for q in range(nb)]; M.S.delete()
    j = pts[step]; M = Model(V, z, (j, j+1), [j], solver); ca = M.cube(cube)
    fl = [M.S.solve(assumptions=ca + M.state(bits, j, q)) for q in range(nb)]; fr = [M.S.solve(assumptions=ca + M.state(bits, j+1, q)) for q in range(nb)]
    out['W'] = [[(M.maxw(ca + M.state(bits, j, q) + M.state(bits, j+1, r)) if fl[q] and fr[r] else NEG) for r in range(nb)] for q in range(nb)]
    M.S.delete(); return out
def full_instance(V, U, solver='cadical153', fam='T8'):
    """whole cycle, all four (or three) fans, family T8 (or 'R': (R) on all five-sets, no GP)"""
    E = Enc()
    if fam == 'T8':
        for r in t8_relations(V, U): E.add_rel(r)
    else:
        for Q in itertools.combinations(range(V), 5): E.add_rel(('R', Q))
    terms = [(u, U[:i], j) for i, u in enumerate(U) for j in fan_slots(V, u)]; pm = [E.slot(V, u, N, j) for (u, N, j) in terms]
    out = E.counter([l for (p, m) in pm for l in (p, -m)]); S = Solver(name=solver, bootstrap_with=E.cl)
    return E, S, out, len(pm)
def decide(V, U, K, solver='cadical153', fam='T8', verify=True):
    """is there a sign function in the family with ordering sum >= K ? returns (sat, checked_sum)"""
    E, S, out, ns = full_instance(V, U, solver, fam); sat = S.solve(assumptions=[out[K + ns]]); val = None
    if sat and verify:
        mdl = S.get_model(); chi = {T: 1 for T in itertools.combinations(range(V), 4)}
        for T, v in E.vid.items(): chi[T] = 1 if mdl[v-1] > 0 else -1
        val = order_sum(chi, V, U)
        rels = t8_relations(V, U) if fam == 'T8' else [('R', Q) for Q in itertools.combinations(range(V), 5)]
        assert all(rel_ok(chi, r) for r in rels), 'model violates a relation'; assert val >= K, 'model sum below K'
    S.delete(); return sat, val
