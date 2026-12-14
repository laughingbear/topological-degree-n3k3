"""ref20 CNF (own code). Variable of triple a<b<c = 1 + C(c,3)+C(b,2)+a (colex; TRUE <=> chi = +1). chi(012) = + unit.
GP: for every x and every 4-set {a<b<c<d} not containing x, the three signed products chi(xab)chi(xcd), -chi(xac)chi(xbd),
chi(xad)chi(xbc) are not all equal (3-term Grassmann-Pluecker, a NECESSARY condition for every uniform rank-3 chirotope).
y_p <-> S_p positive (all four Cramer coefficients equal).  Cardinality: own totalizer with full equivalence: out(k) <-> sum y >= k."""
import itertools
from math import comb
from om20 import pairs

class Enc:
    def __init__(self, N):
        self.N = N; self.nt = comb(N, 3); self.nv = self.nt; self.cl = []
        self.cl.append([self.xv(0, 1, 2)])
        for x in range(N):
            others = [v for v in range(N) if v != x]
            for a, b, c, d in itertools.combinations(others, 4):
                f = [self.lit3(x, a, b), self.lit3(x, c, d), self.lit3(x, a, c), self.lit3(x, b, d), self.lit3(x, a, d), self.lit3(x, b, c)]
                # f[k] = (var, parity) with chi(ordered) = parity * value(var)
                for vals in itertools.product((1, -1), repeat=6):
                    p1 = f[0][1] * vals[0] * f[1][1] * vals[1]
                    p2 = -f[2][1] * vals[2] * f[3][1] * vals[3]
                    p3 = f[4][1] * vals[4] * f[5][1] * vals[5]
                    if p1 == p2 == p3:
                        self.cl.append([(-f[k][0] if vals[k] == 1 else f[k][0]) for k in range(6)])
        self.P = pairs(N); self.y = {}
        for (i, j) in self.P:
            self.nv += 1; yv = self.nv; self.y[(i, j)] = yv
            a, b, c, d = i - 1, i, j - 1, j
            v = [self.xv(b, c, d), self.xv(a, c, d), self.xv(a, b, d), self.xv(a, b, c)]
            par = [1, -1, 1, -1]
            for vals in itertools.product((1, -1), repeat=4):
                lam = [par[k] * vals[k] for k in range(4)]
                posi = lam.count(lam[0]) == 4
                self.cl.append([(-v[k] if vals[k] == 1 else v[k]) for k in range(4)] + [yv if posi else -yv])
        self.ys = [self.y[p] for p in self.P]
    def xv(self, a, b, c):
        return 1 + comb(c, 3) + comb(b, 2) + a
    def lit3(self, a, b, c):
        t = [a, b, c]; s = 1
        for i in range(2):
            for j in range(2 - i):
                if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
        return self.xv(*t), s
    def new(self):
        self.nv += 1; return self.nv
    def totalizer(self):
        """returns list out with out[k-1] <-> (sum ys >= k), k = 1..len(ys); clauses appended to self.cl."""
        def build(lits):
            if len(lits) == 1: return [lits[0]]
            h = len(lits) // 2; L = build(lits[:h]); R = build(lits[h:])
            O = [self.new() for _ in range(len(L) + len(R))]
            p, q = len(L), len(R)
            for a in range(p + 1):
                for b in range(q + 1):
                    if a + b >= 1:       # L>=a and R>=b -> O>=a+b
                        cl = [O[a + b - 1]]
                        if a: cl.append(-L[a - 1])
                        if b: cl.append(-R[b - 1])
                        self.cl.append(cl)
                    if a + b + 1 <= p + q:   # L<a+1 and R<b+1 -> O<a+b+1
                        cl = [-O[a + b]]
                        if a < p: cl.append(L[a])
                        if b < q: cl.append(R[b])
                        self.cl.append(cl)
            return O
        return build(list(self.ys))
    def mask(self, model):
        S = set(v for v in model if 0 < v <= self.nt); m = 0
        for k in range(self.nt):
            if (k + 1) not in S: m |= 1 << k
        return m
