# Own SAT model of uniform neighbourly rank-5 oriented matroids (reader B). Necessary conditions only.
from itertools import combinations, product
from pysat.solvers import Solver

def perm_sign(seq):
    s = sorted(seq); p = [s.index(x) for x in seq]; par = 0
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; par ^= 1
    return -1 if par else 1

class OM:
    def __init__(self, n):
        self.n = n; self.var = {}; k = 0
        for S in combinations(range(n), 5):
            k += 1; self.var[S] = k
        self.nv = k; self.cl = []
        self.gp(); self.neighbourly()
    def lit(self, seq, sign=1):
        # literal that is TRUE iff chi(seq ordered) * sign == +1
        s = tuple(sorted(seq)); v = self.var[s]
        return v if perm_sign(list(seq))*sign == 1 else -v
    def gp(self):
        n = self.n
        for A in combinations(range(n), 3):
            rest = [e for e in range(n) if e not in A]
            for a, b, c, d in combinations(rest, 4):
                A_ = list(A)
                # terms: t1 = chi(Aab)chi(Acd), t2 = -chi(Aac)chi(Abd), t3 = chi(Aad)chi(Abc)
                pairs = [((A_+[a, b]), (A_+[c, d]), 1), ((A_+[a, c]), (A_+[b, d]), -1), ((A_+[a, d]), (A_+[b, c]), 1)]
                vs = []
                for p, q, s in pairs:
                    vs.append((self.lit(p), self.lit(q, s)))   # term = + iff lit1 == lit2 (as +-1 values)
                # forbid all three terms equal
                for target in (1, -1):
                    # enumerate assignments of the 6 literals making every term == target
                    for bits in product((0, 1), repeat=3):
                        clause = []
                        for (l1, l2), bt in zip(vs, bits):
                            # term value: (l1 true)==(l2 true) -> +1
                            t1 = bool(bt)
                            t2 = t1 if target == 1 else (not t1)
                            clause += [-l1 if t1 else l1, -l2 if t2 else l2]
                        self.cl.append(clause)
    def circ(self, six):
        # literal for each element: TRUE iff circuit sign of that element is +
        s = sorted(six); out = {}
        for i in range(6):
            rest = s[:i]+s[i+1:]
            out[s[i]] = self.lit(rest, (-1)**(i+1))
        return out
    def neighbourly(self):
        for six in combinations(range(self.n), 6):
            c = list(self.circ(six).values())
            for four in combinations(c, 4):
                self.cl.append([-l for l in four]); self.cl.append(list(four))
    def deg3(self, v, u, L, others=None):
        # every other named p: circuit of {v,u,L,p} has p,v,u one sign and L the other
        for p in range(self.n):
            if p in (v, u) or p in L: continue
            c = self.circ([v, u] + list(L) + [p])
            ref = c[p]
            for e in [v, u]: self.cl += [[-ref, c[e]], [ref, -c[e]]]
            for e in L: self.cl += [[-ref, -c[e]], [ref, c[e]]]
    def solve(self, name='cadical153', assumptions=[]):
        with Solver(name=name, bootstrap_with=self.cl) as s:
            r = s.solve(assumptions=assumptions)
            model = s.get_model() if r else None
        return r, model
    def chi_from_model(self, model):
        pos = set(l for l in model if l > 0)
        return {S: (1 if v in pos else -1) for S, v in self.var.items()}
