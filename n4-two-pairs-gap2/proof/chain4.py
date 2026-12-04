
# chain4.py (gap-2 variant, Opus 5.5 2026-12-04: z = 4 allowed; optional hypothesis FIX >= fixmin in every model) -- from Fable 5.2, 2026-12-03 (new chat). Abstract max-plus chain for TWO PAIRS U = (0,1,z,z+1), ordering (0,1,z,z+1), in the transfer
# relaxation T8, with no assumption on any fan. Same construction as chain3.py (E3), encoder tp.Enc.
# Fixed points F8, names: ym=V-1, y=0, x=1, xp=2, zm=z-1, z, w=z+1, wp=z+2. A position bit = a triple of names; its value at a free point j
# is chi(sorted(triple+{j})). A fixed bit = a 4-set of names. A cube = list of (4-set of names, sign).
# Step model of edge (j,j+1): points F8 + free points among j,j+1; ALL kept relations inside; full definitions of every slot of the four
# fans on that edge. Nothing else. Weight = sum of those slot values.
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
NEG = -10**6
NAMES = ('ym', 'y', 'x', 'xp', 'zm', 'z', 'w', 'wp')
FOURS = list(itertools.combinations(NAMES, 4)); TRIPLES = list(itertools.combinations(NAMES, 3))
ROWS4 = [('ym', 'y', 'x'), ('y', 'x', 'xp'), ('zm', 'z', 'w'), ('z', 'w', 'wp')]
def order(z): return (0, 1, z, z + 1)
def lab(V, z): return {'ym': V-1, 'y': 0, 'x': 1, 'xp': 2, 'zm': z-1, 'z': z, 'w': z+1, 'wp': z+2}
def F8(V, z): return sorted(lab(V, z).values())
def arc_points(V, z, arc): return list(range(3, z-1)) if arc == 1 else list(range(z+3, V-1))
def arc_edges(V, z, arc): return list(range(2, z-1)) if arc == 1 else list(range(z+2, V-1))
def steps(V, u): return [(u+i) % V for i in range(2, V-2)]
def edge_slots(V, z, e): return [(u, e % V) for u in order(z) if e % V in steps(V, u)]
def FIX_EDGES(V, z): return [V-1, 0, 1, z-1, z, z+1] if z >= 5 else [V-1, 0, 1, 2, 3, 4, 5]   # z = 4: the edge (2,3) joins the two pairs' blocks
def tgt(n): return 2 * n

class Model:
    def __init__(self, V, z, free, edges, solver='cadical195', fixmin=None):
        assert 4 <= z <= V - 5
        self.V, self.z = V, z; E = self.E = tp.Enc(V, order(z)); self.L = lab(V, z); F = set(F8(V, z)); free = tuple(free)
        assert len(F) == 8 and len(free) <= 2 and not set(free) & F and (len(free) < 2 or free[1] == free[0] + 1)
        E.relations(F); E.relations(F | set(free)); self.slots = []
        for e in edges:
            assert {e % V, (e+1) % V} <= F | set(free)
            self.slots += [E.slot(u, j) for (u, j) in edge_slots(V, z, e)]
        for fo in FOURS: self.fvar(fo)
        # "at least k" through negated inputs: sum(neg) <= len - k  (a totalizer output only bounds from above)
        neg = [l for (p, m) in self.slots for l in (-p, m)]
        self.base = []; extra = []
        if fixmin is not None:            # hypothesis FIX >= fixmin; the FIX slots read only brackets inside F8
            fs = [E.slot(u, j) for e in FIX_EDGES(V, z) for (u, j) in edge_slots(V, z, e)]
            fneg = [l for (p, m) in fs for l in (-p, m)]
            self.ftot = ITotalizer(lits=fneg, ubound=len(fneg), top_id=E.nv); E.nv = self.ftot.top_id; extra = self.ftot.cnf.clauses
            k = len(fneg) - (fixmin + len(fs)); assert 0 <= k < len(fneg); self.base = [-self.ftot.rhs[k]]
        for fo in FOURS: self.fvar(fo)
        neg = [l for (p, m) in self.slots for l in (-p, m)]
        self.tot = ITotalizer(lits=neg, ubound=len(neg), top_id=E.nv); self.nneg = len(neg)
        E.nv = self.tot.top_id; self._nv_frozen = E.nv   # (cold review G2, finding 16) no bracket variable may be created after this point
        self.S = Solver(name=solver, bootstrap_with=E.cl + extra + self.tot.cnf.clauses)
    def fvar(self, four):
        v = self.E.var([self.L[a] for a in four]); assert v <= getattr(self, '_nv_frozen', v); return v
    def pvar(self, triple, p):
        v = self.E.var([self.L[a] for a in triple] + [p]); assert v <= getattr(self, '_nv_frozen', v); return v
    def cube(self, cube): return [self.fvar(four) * s for four, s in cube]
    def state(self, bits, p, q): return [self.pvar(b, p) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
    def atleast(self, w):
        """assumption literals for: slot total >= w  (total = #true among [p,-m] minus nslots)"""
        ns = len(self.slots); k = self.nneg - (w + ns)          # allowed number of true negated literals
        if k >= self.nneg: return []
        if k < 0: return None
        return [-self.tot.rhs[k]]
    def maxweight(self, assume):
        assume = self.base + list(assume)
        if not self.S.solve(assumptions=assume): return NEG
        ns = len(self.slots)
        for w in range(ns, -ns - 1, -1):
            a = self.atleast(w)
            if a is not None and self.S.solve(assumptions=assume + a): return w
        raise RuntimeError
    def close(self): self.S.delete()

def step_table(V, z, j, bits, cube=(), solver='cadical195', fixmin=None):
    M = Model(V, z, (j, j+1), [j], solver, fixmin); n = 1 << len(bits); ca = M.base + M.cube(cube)
    fl = [M.S.solve(assumptions=ca + M.state(bits, j, q)) for q in range(n)]
    fr = [M.S.solve(assumptions=ca + M.state(bits, j+1, q)) for q in range(n)]
    T = [[(M.maxweight(ca + M.state(bits, j, q) + M.state(bits, j+1, r)) if fl[q] and fr[r] else NEG) for r in range(n)] for q in range(n)]
    M.close(); return T
def end_vector(V, z, p, e, bits, cube=(), solver='cadical195', fixmin=None):
    M = Model(V, z, (p,), [e], solver, fixmin); ca = M.cube(cube)
    v = [M.maxweight(ca + M.state(bits, p, q)) for q in range(1 << len(bits))]; M.close(); return v
def arc_tables(V, z, arc, bits, cube=(), j=None, solver='cadical195', fixmin=None):
    pts = arc_points(V, z, arc); ed = arc_edges(V, z, arc); assert len(pts) >= 2
    if j is None: j = pts[0]
    assert j in pts[:-1]
    return {'L': end_vector(V, z, pts[0], ed[0], bits, cube, solver, fixmin), 'R': end_vector(V, z, pts[-1], ed[-1], bits, cube, solver, fixmin),
            'W': step_table(V, z, j, bits, cube, solver, fixmin)}
def fin(a): return a > NEG // 2
def mp_vm(v, A): return [max([v[l] + A[l][j] for l in range(len(v)) if fin(v[l]) and fin(A[l][j])] or [NEG]) for j in range(len(A[0]))]
def mp_dot(v, w): return max([a + b for a, b in zip(v, w) if fin(a) and fin(b)] or [NEG])
def chain_bound(T, n):
    v = T['L']
    for _ in range(n - 1): v = mp_vm(v, T['W'])
    return mp_dot(v, T['R'])
def all_lengths(T, parity, short, kmax=40, n0=None):
    """prove chain_bound(T,n) <= tgt(n) - short for ALL n >= n0, n = n0 mod 2 (n0 = 2 even, 1 odd): v_k = L(x)W^(n0-1+2k); if
    v_(k0+1) <= 4 + v_k0 componentwise (finite left entry needs finite right entry) the same holds for all k >= k0 by monotonicity;
    tgt(n+2) = tgt(n) + 4. Bounds for k <= k0 are checked directly."""
    if n0 is None: n0 = 2 if parity == 'even' else 1
    assert n0 % 2 == (0 if parity == 'even' else 1)
    v = T['L']
    for _ in range(n0 - 1): v = mp_vm(v, T['W'])   # (gap-2 variant: start at any n0 of the right parity)
    vals = []
    for k in range(kmax):
        n = n0 + 2*k; bd = mp_dot(v, T['R']); vals.append([n, bd])
        if bd > tgt(n) - short: return {'ok': False, 'fail_n': n, 'bound': bd, 'bounds': vals}
        w = mp_vm(mp_vm(v, T['W']), T['W'])
        if all((not fin(wi)) or (fin(vi) and wi <= vi + 4) for wi, vi in zip(w, v)):
            return {'ok': True, 'k0': k, 'n_k0': n, 'bounds': vals, 'v_k0': v, 'v_k0+1': w}
        v = w
    return {'ok': False, 'fail_n': None, 'bounds': vals}
def fix_model(V, z, solver='cadical195'): return Model(V, z, (), FIX_EDGES(V, z), solver)
