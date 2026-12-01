# "Radon relaxation" (README section 4): chirotope signs of the point configuration (lifted, all positive) on 4-subsets, with
#   (R)  every 5 points have a proper Radon partition (no all-positive circuit)            -- always imposed
#   (GP) three-term Grassmann-Pluecker relations on chosen 6-subsets                        -- optional, by groups
# and link degrees evaluated by the two fans of Lemma W in every twisted map L^(N), N subset of U.
# Question: can  sum_i w_{u_i}(L^(u_1..u_{i-1})) >= K  hold for every ordering of U and every choice of fans?  (real maps: all equal -deg L^(U))
# This is the encoder as cold-reviewed on 2026-11-30 (referee/h3-radon/); only the import of `facets` was inlined.
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def facets(V): return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def psign(T):
    T = list(T); s = 1
    for i in range(len(T)):
        for j in range(i + 1, len(T)):
            if T[i] > T[j]: s = -s
    return s, tuple(sorted(T))
class Enc:
    def __init__(self, V):
        self.V = V; self.F = facets(V); self.var = {S: i + 1 for i, S in enumerate(itertools.combinations(range(V), 4))}
        self.n = len(self.var); self.cl = []; self.fac = {frozenset(G): G for G in self.F}
        for Q in itertools.combinations(range(V), 5):          # (R)
            lits = [(-1) ** i * self.var[tuple(q for q in Q if q != Q[i])] for i in range(5)]
            self.cl.append(lits); self.cl.append([-l for l in lits])
    def new(self): self.n += 1; return self.n
    def lit(self, T, N=()):
        s, S = psign(T); return self.var[S] * s * (-1) ** len(set(T) & set(N))
    def gp(self, six):
        for sg in itertools.combinations(six, 2):
            a, b, c, d = [k for k in six if k not in sg]
            L = [self.lit(sg + (a, b)), self.lit(sg + (c, d)), self.lit(sg + (a, c)), self.lit(sg + (b, d)), self.lit(sg + (a, d)), self.lit(sg + (b, c))]
            for bits in itertools.product((1, -1), repeat=6):
                t = (bits[0] * bits[1], -bits[2] * bits[3], bits[4] * bits[5])
                if t[0] == t[1] == t[2]: self.cl.append([-b_ * l for b_, l in zip(bits, L)])
    def fan(self, u, N, side):
        """literals (P list, M list) of the fan at u in the map L^(N); side=+1: apex u-1, direction -C_{u+1}; side=-1: mirrored"""
        V = self.V; apex, q = ((u - 1) % V, (u + 1) % V) if side == 1 else ((u + 1) % V, (u - 1) % V); P = []; M = []
        for i in range(2, V - 2):
            j, j1 = (u + i) % V, (u + i + 1) % V; g = self.fac[frozenset((apex, u, j, j1))]; lg = self.lit(g, N)
            sub = [self.lit(tuple(q if x == g[t] else x for x in g), N) for t in range(4) if g[t] != u]
            p = self.new(); m = self.new()
            self.cl += [[-p, lg]] + [[-p, -s] for s in sub] + [[p, -lg] + sub]
            self.cl += [[-m, -lg]] + [[-m, s] for s in sub] + [[m, lg] + [-s for s in sub]]
            P.append(p); M.append(m)
        return P, M
    def atleast(self, terms, K):
        lits = []; nm = 0
        for P, M in terms: lits += P + [-m for m in M]; nm += len(M)
        cnf = CardEnc.atleast(lits=lits, bound=K + nm, top_id=self.n, encoding=EncType.totalizer); self.n = max(self.n, cnf.nv); self.cl += cnf.clauses
    def demand(self, U, K, fans=(1, -1), maxord=None, mixed=True):
        import random
        perms = list(itertools.permutations(U))
        if maxord and len(perms) > maxord: random.Random(1).shuffle(perms); perms = perms[:maxord]
        T = {}
        def term(u, N, s):
            if (u, N, s) not in T: T[(u, N, s)] = self.fan(u, N, s)
            return T[(u, N, s)]
        for p in perms:
            chs = itertools.product(fans, repeat=len(U)) if mixed else [(f,) * len(U) for f in fans]
            for ch in chs:
                self.atleast([term(p[i], tuple(sorted(p[:i])), ch[i]) for i in range(len(U))], K)
    def solve(self, tmax=None):
        s = Cadical153(bootstrap_with=self.cl); r = s.solve(); s.delete(); return r
def run(V, U, K, groups=()):
    E = Enc(V); E.demand(U, K)
    for six in groups: E.gp(tuple(sorted(six)))
    t = time.time(); r = E.solve(); return ('SAT' if r else 'UNSAT'), round(time.time() - t, 1)
if __name__ == "__main__":
    # calibration on pairs: the published h = 2 theorems
    for V in (7, 8, 9, 10):
        b = (V - 3) // 2
        for dist in range(1, V // 2 + 1):
            U = (0, dist); nb = {0, dist, 1, V - 1, (dist + 1) % V, (dist - 1) % V}
            r0 = run(V, U, 2 * b); out = f'V={V} b={b} distance={dist}: sum >= 2b with (R) only: {r0[0]}'
            if r0[0] == 'SAT':
                sixes = [s for s in itertools.combinations(sorted(nb | {(dist + 2) % V, (dist - 2) % V, 2 % V, (V - 2) % V}), 6)]
                r1 = run(V, U, 2 * b, sixes); out += f' | + GP on the 6-sets inside pair+neighbours+second neighbours ({len(sixes)}): {r1[0]}'
                if r1[0] == 'SAT':
                    r2 = run(V, U, 2 * b, list(itertools.combinations(range(V), 6))); out += f' | + all GP: {r2[0]}'
            print(out, flush=True)
