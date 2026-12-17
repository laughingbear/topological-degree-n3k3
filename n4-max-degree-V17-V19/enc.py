"""Own SAT encoder (batch 46), written from the definitions.
Formula G(n, K, gp, card): variables x_Q (Q a sorted 4-subset of {0..n}; 0 = the test vector w, 1..n = path C_1..C_n),
x_Q true <=> det > 0. Clauses: 3-term Grassmann-Pluecker relations (all, or only those with 0 among the six labels),
cell indicators and 'J(w) >= K'.  Every real uniform configuration (w, C_1..C_n) with J(w) >= K gives a model."""
import sys, itertools
sys.dont_write_bytecode = True
from pysat.card import CardEnc, EncType

def perm_sign(seq):
    s = 1
    for x in range(len(seq)):
        for y in range(x+1, len(seq)):
            if seq[x] > seq[y]: s = -s
    return s

class Enc:
    def __init__(self, n, gp='w'):
        self.n = n
        self.var = {}
        for q in itertools.combinations(range(n+1), 4):
            self.var[q] = len(self.var) + 1
        self.top = len(self.var)
        self.clauses = []
        self.gp = gp
        self._gp()
    def lit(self, tup, sign):
        """literal saying chi(ordered tup) == sign"""
        s = perm_sign(tup) * sign
        v = self.var[tuple(sorted(tup))]
        return v if s > 0 else -v
    def _gp(self):
        N = range(self.n + 1)
        for a, b in itertools.combinations(N, 2):
            rest = [x for x in N if x not in (a, b)]
            for x1, x2, x3, x4 in itertools.combinations(rest, 4):
                if self.gp == 'w' and 0 not in (a, b, x1, x2, x3, x4): continue
                tups = [(a, b, x1, x2), (a, b, x3, x4), (a, b, x1, x3), (a, b, x2, x4), (a, b, x1, x4), (a, b, x2, x3)]
                ps = [perm_sign(t) for t in tups]
                vs = [self.var[tuple(sorted(t))] for t in tups]
                for bits in itertools.product((1, -1), repeat=6):
                    c = [ps[k] * bits[k] for k in range(6)]     # chi values of the ordered tuples
                    t1 = c[0]*c[1]; t2 = -c[2]*c[3]; t3 = c[4]*c[5]
                    if t1 == t2 == t3:
                        # forbid this assignment: clause = OR of negations
                        self.clauses.append([-vs[k] if bits[k] > 0 else vs[k] for k in range(6)])
    def cells(self):
        n = self.n
        return [(i, j) for i in range(1, n) for j in range(i+2, n)]
    def add_J_atleast(self, K, card='seqcounter'):
        lits = []
        for (i, j) in self.cells():
            g = (i, i+1, j, j+1)
            self.top += 1; P = self.top
            self.top += 1; Nn = self.top
            for d, ind in ((1, P), (-1, Nn)):
                cond = [self.lit(g, d)]
                for k in range(4):
                    t = list(g); t[k] = 0
                    cond.append(self.lit(tuple(t), d))
                if d > 0:
                    for c in cond: self.clauses.append([-P, c])      # P -> positive cell containing w
                    lits.append(P)
                else:
                    self.clauses.append([Nn] + [-c for c in cond])   # negative cell containing w -> N
                    lits.append(-Nn)
        bound = K + len(self.cells())                                # sum P + sum(not N) >= K + #cells  <=> sum P - sum N >= K
        if bound > len(lits):
            self.clauses.append([]); return            # impossible: empty clause
        if bound <= 0: return                            # trivially true
        enc = CardEnc.atleast(lits=lits, bound=bound, top_id=self.top, encoding=getattr(EncType, card))
        self.clauses += enc.clauses
        self.top = max(self.top, enc.nv)
    def write(self, fn, extra=()):
        cl = self.clauses + [list(c) for c in extra]
        with open(fn, 'w') as f:
            f.write(f'p cnf {self.top} {len(cl)}\n')
            for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
        return self.top, len(cl)

if __name__ == '__main__':
    n, K, gp, card, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
    e = Enc(n, gp); e.add_J_atleast(K, card)
    print(n, K, gp, card, *e.write(fn))
