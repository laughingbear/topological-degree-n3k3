"""p439lib.py (Opus, P439): lifting-level versions of statements refuted at the edge-rule / LP level.
Lifting CNF: batch-23 referee's own_om.Enc (unchanged).  term_S = +1 iff the lifting variable of sorted S is true (det4 > 0).
Linear forms are dicts {sorted 4-set (original labels): integer coefficient}; value = sum c_S * term_S."""
import sys, itertools, json
from fractions import Fraction as Fr
from math import comb
ML = '/mnt/user-data/folders/math-lab'
sys.path.insert(0, ML + '/referee-batch23/out/code')
sys.path.insert(0, ML + '/referee-batch17/referee-batch17-2026-12-12/code')
from own_om import Enc, gp_check_full, crossing_sets, chi_from_mask
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))

def chi_from_G(G):
    out = {}
    for t in itertools.combinations(range(len(G)), 3):
        d = det3(*[G[i] for i in t]); assert d != 0, ('non-generic', t)
        out[t] = 1 if d > 0 else -1
    return out

def chi_from_string(N, s):
    T = list(itertools.combinations(range(N), 3)); assert len(T) == len(s)
    return {t: (1 if ch == '+' else -1) for t, ch in zip(T, s)}

def B(n): return sum((j - 1) // 2 for j in range(3, n + 1))   # ceil((j-2)/2)

def crossings(chi, vs):
    """crossing 4-sets (original labels, sorted) of the path through the increasing labels vs"""
    vs = list(vs); m = len(vs)
    sub = {(a, b, c): chi[(vs[a], vs[b], vs[c])] for a, b, c in itertools.combinations(range(m), 3)}
    return {tuple(vs[x] for x in S) for S in crossing_sets(m, sub).values()} if m >= 4 else set()

def X_form(chi, vs): return {S: 1 for S in crossings(chi, vs)}

def sub_form(f, g):
    h = dict(f)
    for S, c in g.items(): h[S] = h.get(S, 0) - c
    return {S: c for S, c in h.items() if c}

def add_form(*fs):
    h = {}
    for f in fs:
        for S, c in f.items(): h[S] = h.get(S, 0) + c
    return {S: c for S, c in h.items() if c}

class Inst:
    """lifting CNF of chi on labels 0..N-1, plus extra constraints"""
    def __init__(self, N, chi):
        self.N, self.chi = N, chi
        self.E = Enc(N, chi); self.top = self.E.nv; self.cl = list(self.E.cl)
    def lit(self, S, c):
        v = self.E.v[tuple(sorted(S))]
        return v if c > 0 else -v
    def ge(self, form, k):
        """add: sum c_S term_S >= k"""
        lits = []; tot = 0
        for S, c in form.items():
            l = self.lit(S, c)
            for _ in range(abs(c)):
                self.top += 1; y = self.top          # y <-> l (fresh copy, so no duplicate literals in the counter)
                self.cl += [[-y, l], [y, -l]]; lits.append(y)
            tot += abs(c)
        need = -(-(k + tot) // 2)
        if need <= 0: return
        if need > len(lits): self.cl.append([]); return
        enc = CardEnc.atleast(lits=lits, bound=need, top_id=self.top, encoding=EncType.totalizer)
        self.top = max(self.top, enc.nv); self.cl += enc.clauses
    def solve(self, names=('cadical153', 'glucose4', 'minisat22')):
        res = []; model = None
        for nm in names:
            with Solver(name=nm, bootstrap_with=self.cl) as s:
                r = s.solve(); res.append(r)
                if r and model is None: model = s.get_model()
        assert len(set(res)) == 1, ('solvers disagree', res)
        return res[0], model
    def values(self, model):
        ms = set(l for l in model if l > 0)
        return {S: (1 if v in ms else -1) for S, v in self.E.v.items()}
    def check(self, model):
        val = self.values(model)
        ok = gp_check_full(self.N, val)
        ok2 = all(val[S] == self.chi[S[:3]] for S in val if S[3] == self.N)
        return ok and ok2, val
    def maximise(self, form):
        """exact max of sum c_S term_S over liftings satisfying self.cl (RC2); returns (value, val-dict)"""
        w = WCNF()
        for c in self.cl: w.append(c)
        tot = 0
        for S, c in form.items():
            w.append([self.lit(S, c)], weight=abs(c)); tot += abs(c)
        with RC2(w) as r:
            m = r.compute()
            if m is None: return None, None
            cost = r.cost
        ok, val = self.check(m); assert ok
        v = sum(c * val[S] for S, c in form.items()); assert v == tot - 2 * cost
        return v, val

def evalf(form, val): return sum(c * val[S] for S, c in form.items())
