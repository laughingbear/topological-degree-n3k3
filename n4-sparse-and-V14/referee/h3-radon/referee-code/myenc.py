# Referee's own encoder of the "Radon relaxation" (written from CLAIMS.md, sharing no code with rad.py):
# own variable numbering, own (R)/GP clause generation, own fan clauses, own totalizer.
import itertools
from myref import facets, permsign

class MyEnc:
    def __init__(self, V):
        self.V = V; self.F = facets(V); self.byset = {frozenset(G): G for G in self.F}
        subs = list(itertools.combinations(range(V), 4)); self.var = {S: len(subs) - i for i, S in enumerate(subs)}   # reversed numbering
        self.n = len(subs); self.cl = []; self.T = {}
        self.TRUE = self.new(); self.cl.append([self.TRUE])
    def new(self): self.n += 1; return self.n
    def lit(self, T, N=()):
        return self.var[tuple(sorted(T))] * permsign(T) * (-1) ** len(set(T) & set(N))
    def radon(self):
        for Q in itertools.combinations(range(self.V), 5):
            a = [self.lit(Q[:i] + Q[i + 1:]) * (1 if i % 2 == 0 else -1) for i in range(5)]
            self.cl.append(a); self.cl.append([-x for x in a])
    def gp(self, six):
        six = tuple(sorted(six))
        for sg in itertools.combinations(six, 2):
            a, b, c, d = [k for k in six if k not in sg]
            pairs = [(self.lit(sg + (a, b)), self.lit(sg + (c, d)), 1), (self.lit(sg + (a, c)), self.lit(sg + (b, d)), -1), (self.lit(sg + (a, d)), self.lit(sg + (b, c)), 1)]
            # term_i = coef_i * x_i * y_i.  Forbid: all terms > 0, and all terms < 0.
            for target in (1, -1):
                # term_i == target  <=>  (x_i == y_i) iff coef_i*target == 1
                opts = []
                for x, y, coef in pairs:
                    if coef * target == 1: opts.append([(x, y), (-x, -y)])      # x == y: both true or both false
                    else: opts.append([(x, -y), (-x, y)])                        # x != y
                for ch in itertools.product(*opts):
                    self.cl.append([-l for pr in ch for l in pr])
    def allgp(self):
        for six in itertools.combinations(range(self.V), 6): self.gp(six)
    def fan(self, u, N, side):
        """one literal pair (plus, minus) per slot"""
        key = (u, tuple(sorted(N)), side)
        if key in self.T: return self.T[key]
        V = self.V; apex, q = (u - side) % V, (u + side) % V; out = []
        for i in range(2, V - 2):
            j = (u + i) % V; G = self.byset[frozenset((apex, u, j, (j + 1) % V))]; s = self.lit(G, N)
            c = self.new()          # c <-> slot covers: each of the three substituted determinants has sign opposite to s
            diffs = []
            for t in range(4):
                if G[t] == u: continue
                T = list(G); T[t] = q; r = self.lit(T, N); e = self.new()   # e <-> (r != s)
                self.cl += [[-e, r, s], [-e, -r, -s], [e, r, -s], [e, -r, s]]; diffs.append(e)
            self.cl += [[-c, e] for e in diffs] + [[c] + [-e for e in diffs]]
            p = self.new(); m = self.new()
            self.cl += [[-p, c], [-p, s], [p, -c, -s], [-m, c], [-m, -s], [m, -c, s]]
            out.append((p, m))
        self.T[key] = out; return out
    def merge(self, A, B):
        """unary 'at least' numbers: out[k-1] true => (at least k of the inputs true).  Only that direction is encoded."""
        if not A: return B
        if not B: return A
        out = [self.new() for _ in range(len(A) + len(B))]
        for i in range(len(A) + 1):
            for j in range(len(B) + 1):
                if i + j == len(out): continue
                c = [-out[i + j]]                  # out_{i+j+1} -> A_{i+1} or B_{j+1}
                if i < len(A): c.append(A[i])
                if j < len(B): c.append(B[j])
                self.cl.append(c)
        return out
    def count(self, lits):
        if len(lits) <= 1: return list(lits)
        h = len(lits) // 2; return self.merge(self.count(lits[:h]), self.count(lits[h:]))
    def fancount(self, u, N, side):
        key = ('cnt', u, tuple(sorted(N)), side)
        if key not in self.T:
            f = self.fan(u, N, side); self.T[key] = self.count([p for p, m in f] + [-m for p, m in f])   # = w + (number of slots)
        return self.T[key]
    def demand(self, U, K, mixed=True, sides=(1, -1)):
        V = self.V; ns = V - 4
        for p in itertools.permutations(U):
            chs = itertools.product(sides, repeat=len(U)) if mixed else [(s,) * len(U) for s in sides]
            for ch in chs:
                tot = []
                for i in range(len(U)): tot = self.merge(tot, self.fancount(p[i], p[:i], ch[i]))
                need = K + ns * len(U)
                if need > len(tot): self.cl.append([])
                elif need >= 1: self.cl.append([tot[need - 1]])
    def dimacs(self, path):
        with open(path, 'w') as f:
            f.write(f'p cnf {self.n} {len(self.cl)}\n')
            for c in self.cl: f.write(' '.join(map(str, c)) + ' 0\n')

def solve(E, solver='g4', proof=None, assumptions=()):
    from pysat.solvers import Solver
    s = Solver(name=solver, bootstrap_with=E.cl, with_proof=proof is not None)
    r = s.solve(assumptions=list(assumptions)); model = s.get_model() if r else None
    if proof is not None and not r:
        with open(proof, 'w') as f: f.write('\n'.join(s.get_proof()) + '\n')
    s.delete(); return r, model
