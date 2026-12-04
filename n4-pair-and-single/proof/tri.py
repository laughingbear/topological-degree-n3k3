
# tri.py -- Fable 5.2, 2026-12-03 (branch session). Full transfer instance WITHOUT any assumption on t's fan, and exact maxima of
# sums of slot values by a totalizer with assumption-driven bounds.  Uses tchain.Enc (relations, slots) only.
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc
from pysat.solvers import Solver
from pysat.card import ITotalizer

def full(V, t):
    E = tc.Enc(V, t)
    for j in range(V): E.relations(set(E.F7) | {j, (j + 1) % V})
    return E

def pieces(V, t):
    """edge -> list of (fan, j) slots; and the split FIX / ARC1 / ARC2 of all slots of fans 0, 1, t"""
    sl = {}
    for u in (0, 1, t):
        for j in tc.fan_steps(V, u): sl.setdefault(j, []).append((u, j))
    FIXe = [t - 1, t, V - 1, 0, 1]; A1 = list(range(2, t - 1)); A2 = list(range(t + 1, V - 1))
    assert sorted(FIXe + A1 + A2) == sorted(sl.keys()), (sorted(FIXe + A1 + A2), sorted(sl.keys()))
    P = {'FIX': [s for e in FIXe for s in sl[e]], 'ARC1': [s for e in A1 for s in sl[e]], 'ARC2': [s for e in A2 for s in sl[e]]}
    assert sum(len(v) for v in P.values()) == 3 * (V - 4)
    return sl, P

class Opt:
    def __init__(self, E, solver='cadical195'):
        self.E = E; self.S = Solver(name=solver, bootstrap_with=E.cl); self.ncl = len(E.cl); self.tots = {}
    def flush(self):
        for c in self.E.cl[self.ncl:]: self.S.add_clause(c)
        self.ncl = len(self.E.cl)
    def tot(self, terms, neg=False):
        """ITotalizer encodes only UPPER bounds (-rhs[k] forces #true <= k); for lower bounds a second totalizer on the negated literals."""
        key = (tuple(terms), neg)
        if key not in self.tots:
            L = []
            for (u, j) in terms: p, m = self.E.slot(u, j); L += [p, -m]
            if neg: L = [-l for l in L]
            self.flush()
            T = ITotalizer(lits=L, ubound=len(L), top_id=self.E.nv); self.E.nv = T.top_id
            for c in T.cnf.clauses: self.S.add_clause(c)
            self.tots[key] = (T.rhs, len(terms))
        return self.tots[key]
    def ge(self, terms, K):
        """assumptions for sum(values) >= K:  #true >= K + n  <=>  #false <= n - K"""
        rhs, n = self.tot(terms, True); k = n - K
        if k >= 2 * n: return []
        if k < 0: return None
        return [-rhs[k]]
    def le(self, terms, K):
        rhs, n = self.tot(terms, False); k = K + n
        if k >= 2 * n: return []
        if k < 0: return None
        return [-rhs[k]]
    def solve(self, assume): return self.S.solve(assumptions=list(assume))
    def maximum(self, terms, assume=(), hi=None):
        n = len(terms); K = n if hi is None else hi
        if not self.solve(assume): return None
        while True:
            a = self.ge(terms, K)
            if a is not None and self.solve(list(assume) + a): return K
            K -= 1
