
# copies.py -- Fable 5.2, 2026-12-03. "Copy" formulation of the abstract chain: every step model gets its own copy of ALL variables;
# copies of neighbouring steps are tied only on selected position bits of their common free point, and on selected fixed bits.
# SAT with all pair-slot weights summed >= K  <=>  the abstract chain bound with that bit set is >= K.  Used to FIND bit sets (UNSAT cores).
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc, abschain as ab
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

class Copies:
    def __init__(self, V, t, arc, share_fixed_all=False):
        self.V, self.t, self.arc = V, t, arc
        pts = list(range(3, t - 1)) if arc == 1 else list(range(t + 2, V - 1)); self.pts = pts; n = len(pts)
        first_edge, last_edge = (2, t - 2) if arc == 1 else (t + 1, V - 2)
        specs = [((pts[0],), [first_edge])] + [((pts[i], pts[i + 1]), [pts[i]]) for i in range(n - 1)] + [((pts[-1],), [last_edge])]
        self.cl = []; self.nv = 0; self.maps = []; lits = []; self.nterms = 0
        for grp, edges in specs:
            M = ab.Local(V, t, [grp], edges); sl = []
            for e in edges: sl += M.pair_slots(e)
            off = self.nv; sh = lambda l, off=off: (abs(l) + off) * (1 if l > 0 else -1)
            self.cl += [[sh(l) for l in c] for c in M.E.cl]; self.nv += M.E.nv
            self.maps.append((M, off, grp))
            for p, m in sl: lits += [sh(p), -sh(m)]; self.nterms += 1
            M.S.delete()
        self.wlits = lits
        # selectors
        self.psel = {}; self.fsel = {}
        L = ab.lab(V, t)
        for tr in itertools.combinations(ab.NAMES, 3):
            self.nv += 1; s = self.psel[tr] = self.nv
            for i in range(len(self.maps) - 1):
                (M1, o1, g1), (M2, o2, g2) = self.maps[i], self.maps[i + 1]; p = pts[i]; assert p in g1 and p in g2
                x = M1.E.var([L[a] for a in tr] + [p]) + o1; y = M2.E.var([L[a] for a in tr] + [p]) + o2
                self.cl += [[-s, -x, y], [-s, x, -y]]
        for fo in itertools.combinations(ab.NAMES, 4):
            self.nv += 1; s = self.fsel[fo] = self.nv
            for i in range(len(self.maps) - 1):
                (M1, o1, _), (M2, o2, _) = self.maps[i], self.maps[i + 1]
                x = M1.E.var([L[a] for a in fo]) + o1; y = M2.E.var([L[a] for a in fo]) + o2
                self.cl += [[-s, -x, y], [-s, x, -y]]
    def fixed_units(self, four, sign):
        L = ab.lab(self.V, self.t); return [[sign * (M.E.var([L[a] for a in four]) + off)] for M, off, _ in self.maps]
    def solver(self, K, units=()):
        c = CardEnc.atleast(lits=self.wlits, bound=K + self.nterms, top_id=self.nv, encoding=EncType.seqcounter)
        return Solver(name='cadical195', bootstrap_with=self.cl + c.clauses + [list(u) for u in units])

def min_core(S, sels):
    """deletion-minimal subset of selector assumptions keeping UNSAT (None if SAT with all)"""
    if S.solve(assumptions=sels): return None
    core = [l for l in S.get_core() if l in set(sels)]
    for l in list(core):
        trial = [x for x in core if x != l]
        if not S.solve(assumptions=trial): core = trial
    return core
