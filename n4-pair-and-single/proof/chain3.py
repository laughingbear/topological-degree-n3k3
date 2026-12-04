
# chain3.py -- Fable 5.2, 2026-12-03 (branch session). Three-fan abstract max-plus chain for the transfer relaxation, with NO assumption
# on any fan (no Lemma T conditions anywhere).  Encoder: tchain.Enc (relations, slots).
# Names of the fixed points: ym = V-1, y = 0, x = 1, xp = 2, tm = t-1, t, tp = t+1.   A position bit is a triple of names; its value at a
# free point j is chi(sorted(triple + {j})).  A fixed bit is a 4-set of names.  A cube is a list of (4-set of names, sign).
# Step model of an edge e = (j, j+1): the points F7 + (free points among j, j+1); ALL kept relations inside this point set; the full
# definitions of every slot of the fans 0, 1, t that sits on the edge e.  Nothing else.  (Soundness: the restriction of any solution of the
# transfer family to these points satisfies all of this.)  Weights = sum of the slot values of fans 0, 1, t on the edge.
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc
from pysat.solvers import Solver
NEG = -10**6
NAMES = ('ym', 'y', 'x', 'xp', 'tm', 't', 'tp')
FOURS = list(itertools.combinations(NAMES, 4)); TRIPLES = list(itertools.combinations(NAMES, 3))
ROWS3 = [('ym', 'y', 'x'), ('y', 'x', 'xp'), ('tm', 't', 'tp')]          # the three row signs R'_0(j), R'_1(j), R'_t(j) (up to fixed signs)
def lab(V, t): return {'ym': V - 1, 'y': 0, 'x': 1, 'xp': 2, 'tm': t - 1, 't': t, 'tp': t + 1}
def arc_points(V, t, arc): return list(range(3, t - 1)) if arc == 1 else list(range(t + 2, V - 1))
def arc_edges(V, t, arc): return list(range(2, t - 1)) if arc == 1 else list(range(t + 1, V - 1))
def edge_slots(V, t, e): return [(u, e % V) for u in (0, 1, t) if e % V in tc.fan_steps(V, u)]
FIX_EDGES = lambda V, t: [t - 1, t, V - 1, 0, 1]
def tgt(n): return (3 * n + 1) // 2                                       # claimed max of an arc total: 3n/2 (n even), (3n+1)/2 (n odd)

class Model:
    def __init__(self, V, t, free, edges, solver='cadical195'):
        assert 4 <= t <= V - 3
        self.V, self.t = V, t; E = self.E = tc.Enc(V, t); self.L = lab(V, t); F = set(E.F7); free = tuple(free)
        assert len(free) <= 2 and not set(free) & F and (len(free) < 2 or free[1] == free[0] + 1)
        E.relations(F); E.relations(F | set(free)); self.slots = []
        for e in edges:
            assert {e % V, (e + 1) % V} <= F | set(free)
            self.slots += [E.slot(u, j) for (u, j) in edge_slots(V, t, e)]
        self.S = Solver(name=solver, bootstrap_with=E.cl)
    def fvar(self, four): return self.E.var([self.L[a] for a in four])
    def pvar(self, triple, p): return self.E.var([self.L[a] for a in triple] + [p])
    def cube(self, cube): return [self.fvar(four) * s for four, s in cube]
    def state(self, bits, p, q): return [self.pvar(b, p) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
    def maxweight(self, assume):
        """exact max of the sum of the model's slot values under the assumptions; NEG if infeasible"""
        S = self.S; sl = self.slots; n = len(sl)
        if not S.solve(assumptions=assume): return NEG
        low = lambda vec: [l for (p, m), a in zip(sl, vec) for l in ([p] if a == 1 else ([-m] if a == 0 else []))]
        for w in range(n, -n - 1, -1):
            for vec in itertools.product((1, 0, -1), repeat=n):
                if sum(vec) == w and S.solve(assumptions=assume + low(vec)): return w
        raise RuntimeError
    def close(self): self.S.delete()

def step_table(V, t, j, bits, cube=(), solver='cadical195'):
    M = Model(V, t, (j, j + 1), [j], solver); n = 1 << len(bits); ca = M.cube(cube)
    fl = [M.S.solve(assumptions=ca + M.state(bits, j, q)) for q in range(n)]
    fr = [M.S.solve(assumptions=ca + M.state(bits, j + 1, q)) for q in range(n)]
    T = [[(M.maxweight(ca + M.state(bits, j, q) + M.state(bits, j + 1, r)) if fl[q] and fr[r] else NEG) for r in range(n)] for q in range(n)]
    M.close(); return T
def end_vector(V, t, p, e, bits, cube=(), solver='cadical195'):
    M = Model(V, t, (p,), [e], solver); ca = M.cube(cube)
    v = [M.maxweight(ca + M.state(bits, p, q)) for q in range(1 << len(bits))]; M.close(); return v
def arc_tables(V, t, arc, bits, cube=(), j=None, solver='cadical195'):
    """L, R end vectors and the single step table W of an arc (the chain is homogeneous: every interior edge has the same model)"""
    pts = arc_points(V, t, arc); ed = arc_edges(V, t, arc); assert len(pts) >= 2
    if j is None: j = pts[0]
    assert j in pts[:-1]
    return {'L': end_vector(V, t, pts[0], ed[0], bits, cube, solver), 'R': end_vector(V, t, pts[-1], ed[-1], bits, cube, solver),
            'W': step_table(V, t, j, bits, cube, solver)}

# ---- max-plus (integers; NEG = minus infinity) ----
def fin(a): return a > NEG // 2
def mp_vm(v, A): return [max([v[l] + A[l][j] for l in range(len(v)) if fin(v[l]) and fin(A[l][j])] or [NEG]) for j in range(len(A[0]))]
def mp_dot(v, w): return max([a + b for a, b in zip(v, w) if fin(a) and fin(b)] or [NEG])
def chain_bound(T, n):
    v = T['L']
    for _ in range(n - 1): v = mp_vm(v, T['W'])
    return mp_dot(v, T['R'])
def all_lengths(T, parity, short, kmax=40):
    """prove chain_bound(T, n) <= tgt(n) - short for ALL n >= n0 with n = n0 mod 2 (n0 = 2 even, 1 odd).
    v_k = L (x) W^(n0-1+2k).  If v_(k0+1) <= 3 + v_k0 componentwise (a -inf entry on the left always passes; a finite entry on the left needs
    a finite entry on the right), then by monotonicity of (x) the same holds for all k >= k0, so bound(n0+2k) <= bound(n0+2k0) + 3(k-k0);
    tgt(n+2) = tgt(n) + 3.  The bounds for k <= k0 are checked directly."""
    n0 = 2 if parity == 'even' else 1; v = T['L']
    if n0 == 2: v = mp_vm(v, T['W'])
    vals = []
    for k in range(kmax):
        n = n0 + 2 * k; bd = mp_dot(v, T['R']); vals.append([n, bd])
        if bd > tgt(n) - short: return {'ok': False, 'fail_n': n, 'bound': bd, 'bounds': vals}
        w = mp_vm(mp_vm(v, T['W']), T['W'])
        if all((not fin(wi)) or (fin(vi) and wi <= vi + 3) for wi, vi in zip(w, v)):
            return {'ok': True, 'k0': k, 'n_k0': n, 'bounds': vals, 'v_k0': v, 'v_k0+1': w}
        v = w
    return {'ok': False, 'fail_n': None, 'bounds': vals}

def fix_model(V, t, solver='cadical195'):
    return Model(V, t, (), FIX_EDGES(V, t), solver)
