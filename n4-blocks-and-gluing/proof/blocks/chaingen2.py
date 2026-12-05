# chaingen2.py -- job 024 (2026-12-04, Opus 5.5): chaingen.py + an optional FIX upper bound (fixmax), so a case can assume FIX = f exactly.
# Original header of chaingen.py (P116) follows; nothing else changed.
# chaingen.py -- P116 (2026-12-04, Opus 5.5). A generic version of chain4.py (addenda 14 and 15; shipped here as chain4_addendum15.py) for any U whose fixed set F = tp.fixed(V, U) is
# ONE block of consecutive points (here U = (0,1,3,4), F = {V-1,0,...,5}) and ONE arc of free points after it.
# Same construction: step model of edge (j,j+1) = F + {j, j+1} with ALL kept relations inside and the full slot definitions of the fans on that
# edge; end models = F + one free point; state = chosen "position bits" chi(triple + {p}) at a free point p (triples of F); a cube = signs of
# 4-subsets of F. Upper bound on the arc total for every length by max-plus products, with a period check of slope `inc` per two points.
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
NEG = -10**6
class Shape:
    def __init__(self, V, U):
        self.V, self.U = V, tuple(U); self.F = tp.fixed(V, U); Fs = set(self.F)
        # the fixed block must be consecutive: F = {a, a+1, ..., a+len-1} mod V; the arc = the rest
        start = [x for x in self.F if (x - 1) % V not in Fs]; assert len(start) == 1, 'fixed set is not one block'
        a = start[0]; self.block = [(a + i) % V for i in range(len(self.F))]; last = self.block[-1]
        self.arc = [(last + 1 + i) % V for i in range(V - len(self.F))]
        self.fix_edges = self.block[:-1]                       # edges (j, j+1) with both ends in F
        self.arc_edges = [last] + self.arc                     # edges from the last fixed point through the arc to the first fixed point
        self.FOURS = list(itertools.combinations(self.F, 4)); self.TRIPLES = list(itertools.combinations(self.F, 3))
        self.ROWS = [tuple(sorted({(u - 1) % V, u, (u + 1) % V})) for u in self.U]
    def steps(self, u): return [(u + i) % self.V for i in range(2, self.V - 2)]
    def edge_slots(self, e): return [(u, e % self.V) for u in self.U if e % self.V in self.steps(u)]
class Model:
    def __init__(self, sh, free, edges, solver='cadical195', fixmin=None, fixmax=None):
        self.sh = sh; V = sh.V; E = self.E = tp.Enc(V, sh.U); F = set(sh.F); free = tuple(free)
        assert not set(free) & F and len(free) <= 2
        E.relations(F); E.relations(F | set(free)); self.slots = []
        for e in edges:
            assert {e % V, (e + 1) % V} <= F | set(free)
            self.slots += [E.slot(u, j) for (u, j) in sh.edge_slots(e)]
        self.base = []; extra = []; self.ftot_clauses = []
        if fixmin is not None:
            fs = [E.slot(u, j) for e in sh.fix_edges for (u, j) in sh.edge_slots(e)]
            fneg = [l for (p, m) in fs for l in (-p, m)]
            ft = ITotalizer(lits=fneg, ubound=len(fneg), top_id=E.nv); E.nv = ft.top_id; extra = ft.cnf.clauses
            k = len(fneg) - (fixmin + len(fs)); self.ftot_clauses = extra
            if k < 0: v = E.new(); E.cl.append([-v]); self.base = [v]          # FIX >= fixmin > nFIX: impossible
            else: self.base = [-ft.rhs[k]] if k < len(fneg) else []          # k >= len(fneg): FIX >= fixmin holds for every assignment
            if fixmax is not None:                      # a totalizer only bounds from above: FIX <= fixmax via a second one on the POSITIVE literals
                fpos = [l for (p, m) in fs for l in (p, -m)]   # true count = nFIX + FIX; FIX <= fixmax <=> count <= nFIX + fixmax
                ft2 = ITotalizer(lits=fpos, ubound=len(fpos), top_id=E.nv); E.nv = ft2.top_id; extra = extra + ft2.cnf.clauses; self.ftot_clauses = extra
                k2 = len(fs) + fixmax
                if k2 < 0: v = E.new(); E.cl.append([-v]); self.base.append(v)   # FIX <= fixmax < -nFIX: impossible
                elif k2 < len(fpos): self.base.append(-ft2.rhs[k2])
        for fo in sh.FOURS: E.var(fo)
        for t in sh.TRIPLES:
            for p in free: E.var(list(t) + [p])
        neg = [l for (p, m) in self.slots for l in (-p, m)]; self.nneg = len(neg); tc = []
        if neg: self.tot = ITotalizer(lits=neg, ubound=len(neg), top_id=E.nv); E.nv = self.tot.top_id; tc = self.tot.cnf.clauses
        self._frozen = E.nv
        self.S = Solver(name=solver, bootstrap_with=E.cl + extra + tc)
    def var(self, S):
        v = self.E.var(list(S)); assert v <= self._frozen; return v
    def cube(self, cube): return [self.var(f) * s for f, s in cube]
    def state(self, bits, p, q): return [self.var(list(b) + [p]) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
    def atleast(self, w):
        ns = len(self.slots); k = self.nneg - (w + ns)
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
def tables(sh, bits, cube=(), solver='cadical195', fixmin=None, j=None, fixmax=None):
    arc, ed = sh.arc, sh.arc_edges; assert len(arc) >= 3
    if j is None: j = arc[1]
    assert j in arc[:-1]
    def endv(p, e):
        M = Model(sh, (p,), [e], solver, fixmin, fixmax); ca = M.base + M.cube(cube)
        v = [M.maxweight(ca + M.state(bits, p, q)) for q in range(1 << len(bits))]; M.close(); return v
    M = Model(sh, (j, (j + 1) % sh.V), [j], solver, fixmin, fixmax); n = 1 << len(bits); ca = M.base + M.cube(cube)
    fl = [M.S.solve(assumptions=ca + M.state(bits, j, q)) for q in range(n)]
    fr = [M.S.solve(assumptions=ca + M.state(bits, (j + 1) % sh.V, q)) for q in range(n)]
    W = [[(M.maxweight(M.cube(cube) + M.state(bits, j, q) + M.state(bits, (j + 1) % sh.V, r)) if fl[q] and fr[r] else NEG) for r in range(n)] for q in range(n)]
    M.close()
    return {'L': endv(arc[0], ed[0]), 'R': endv(arc[-1], ed[-1]), 'W': W}
def fin(a): return a > NEG // 2
def mp_vm(v, A): return [max([v[l] + A[l][k] for l in range(len(v)) if fin(v[l]) and fin(A[l][k])] or [NEG]) for k in range(len(A[0]))]
def mp_dot(v, w): return max([a + b for a, b in zip(v, w) if fin(a) and fin(b)] or [NEG])
def bound(T, n):
    v = T['L']
    for _ in range(n - 1): v = mp_vm(v, T['W'])
    return mp_dot(v, T['R'])
def all_lengths(T, n0, target, inc, kmax=40):
    """prove bound(n) <= target(n) for all n = n0 + 2k, where target(n + 2) = target(n) + inc: v_k = L (x) W^(n0-1+2k);
    if v_(k0+1) <= v_k0 + inc componentwise (finite left needs finite right), the bound grows by at most inc per step from k0 on."""
    assert all(target(n0 + 2 * k + 2) == target(n0 + 2 * k) + inc for k in range(5))
    v = T['L']
    for _ in range(n0 - 1): v = mp_vm(v, T['W'])
    vals = []
    for k in range(kmax):
        n = n0 + 2 * k; bd = mp_dot(v, T['R']); vals.append([n, bd])
        if bd > target(n): return {'ok': False, 'fail_n': n, 'bound': bd, 'bounds': vals}
        w = mp_vm(mp_vm(v, T['W']), T['W'])
        if all((not fin(wi)) or (fin(vi) and wi <= vi + inc) for wi, vi in zip(w, v)):
            return {'ok': True, 'k0': k, 'n_k0': n, 'bounds': vals}
        v = w
    return {'ok': False, 'fail_n': None, 'bounds': vals}
def fix_max(sh, solver='cadical195'):
    M = Model(sh, (), sh.fix_edges, solver); r = M.maxweight([]); M.close(); return r
