# Groundwork for U = {-2,0,1,3}: pat.py's encoder (lattice demand) + optional (R) and GP, each 5-set / 6-set behind a selector.
import itertools, sys, os, time
sys.path.insert(0, os.environ.get('SOLVER', os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-sparse-and-V14','solver')))  # folder with pat.py (addendum 7)
import pat
from pysat.solvers import Cadical153
class E4(pat.Enc):
    def __init__(self, V, U, dmax):
        super().__init__(V, radon=False)
        self.demand_lattice(tuple(sorted(U)), dmax)
        self.sel = {}                       # key -> selector literal
    def add_group(self, key, clauses):
        s = self.new(); self.sel[key] = s
        self.cl += [c + [-s] for c in clauses]
    def radon5(self, Q):
        lits = [(-1) ** i * self.var[tuple(q for q in Q if q != Q[i])] for i in range(5)]
        self.add_group(('R', Q), [lits, [-l for l in lits]])
    def gp6(self, six):
        cl = []
        for sg in itertools.combinations(six, 2):
            a, b, c, d = [k for k in six if k not in sg]
            L = [self.lit(sg + (a, b)), self.lit(sg + (c, d)), self.lit(sg + (a, c)), self.lit(sg + (b, d)), self.lit(sg + (a, d)), self.lit(sg + (b, c))]
            for bits in itertools.product((1, -1), repeat=6):
                t = (bits[0] * bits[1], -bits[2] * bits[3], bits[4] * bits[5])
                if t[0] == t[1] == t[2]: cl.append([-b_ * l for b_, l in zip(bits, L)])
        self.add_group(('G', six), cl)
def build(V, U, d, R=True, G=True):
    e = E4(V, U, d)
    if R:
        for Q in itertools.combinations(range(V), 5): e.radon5(Q)
    if G:
        for S in itertools.combinations(range(V), 6): e.gp6(S)
    return e
