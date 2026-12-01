# Pattern-only survey: signs chi(S) of 4-subsets are FREE (no (R), no Grassmann-Pluecker clauses).
# Fans exactly as in rad.py (cold-reviewed 11-30).  For a vertex set U, every ordering u_1..u_h and every choice of
# fans, the sum  sum_i w_{u_i}(L^(u_1..u_{i-1}))  equals deg L - deg L^(U) = S(U) for every map L (formula A1).
# Lemma W holds at pattern level (the two literals behind the fold rule are the same 4-set with opposite permutation
# signs), so every deficit b - w is >= 0, which the lattice demand below uses.  We ask for the largest K such that
# all these sums can be >= K simultaneously.  New here: the demand over all orderings/fans is encoded as a longest-
# path condition on the subset lattice ("deficit" b - w of every term >= 0 by Lemma W), not one constraint per ordering.
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import ITotalizer, CardEnc, EncType
def facets(V): return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def psign(T):
    T = list(T); s = 1
    for i in range(len(T)):
        for j in range(i + 1, len(T)):
            if T[i] > T[j]: s = -s
    return s, tuple(sorted(T))
class Enc:
    def __init__(self, V, radon=False):
        self.V = V; self.F = facets(V); self.var = {S: i + 1 for i, S in enumerate(itertools.combinations(range(V), 4))}
        self.n = len(self.var); self.cl = []; self.fac = {frozenset(G): G for G in self.F}
        if radon:
            for Q in itertools.combinations(range(V), 5):
                lits = [(-1) ** i * self.var[tuple(q for q in Q if q != Q[i])] for i in range(5)]
                self.cl.append(lits); self.cl.append([-l for l in lits])
    def new(self): self.n += 1; return self.n
    def lit(self, T, N=()):
        s, S = psign(T); return self.var[S] * s * (-1) ** len(set(T) & set(N))
    def fan(self, u, N, side):   # verbatim from rad.py
        V = self.V; apex, q = ((u - 1) % V, (u + 1) % V) if side == 1 else ((u + 1) % V, (u - 1) % V); P = []; M = []
        for i in range(2, V - 2):
            j, j1 = (u + i) % V, (u + i + 1) % V; g = self.fac[frozenset((apex, u, j, j1))]; lg = self.lit(g, N)
            sub = [self.lit(tuple(q if x == g[t] else x for x in g), N) for t in range(4) if g[t] != u]
            p = self.new(); m = self.new()
            self.cl += [[-p, lg]] + [[-p, -s] for s in sub] + [[p, -lg] + sub]
            self.cl += [[-m, -lg]] + [[-m, s] for s in sub] + [[m, lg] + [-s for s in sub]]
            P.append(p); M.append(m)
        return P, M
    # ---- old-style demand (one cardinality constraint per ordering and fan choice), for cross-checks
    def atleast(self, terms, K):
        lits = []; nm = 0
        for P, M in terms: lits += P + [-m for m in M]; nm += len(M)
        cnf = CardEnc.atleast(lits=lits, bound=K + nm, top_id=self.n, encoding=EncType.totalizer); self.n = max(self.n, cnf.nv); self.cl += cnf.clauses
    def demand_old(self, U, K):
        T = {}
        def term(u, N, s):
            if (u, N, s) not in T: T[(u, N, s)] = self.fan(u, N, s)
            return T[(u, N, s)]
        for p in itertools.permutations(U):
            for ch in itertools.product((1, -1), repeat=len(U)):
                self.atleast([term(p[i], tuple(sorted(p[:i])), ch[i]) for i in range(len(U))], K)
    # ---- lattice demand: G[N][d] true  ==>  every path (ordering + fans) to N has total deficit <= d
    def demand_lattice(self, U, dmax):
        V = self.V; n = V - 4; b = (V - 3) // 2; h = len(U); U = tuple(sorted(U)); self.Yle = {}
        for u in U:
            rest = [x for x in U if x != u]
            for r in range(h):
                for N in itertools.combinations(rest, r):
                    for s in (1, -1):
                        P, M = self.fan(u, N, s); lits = P + [-m for m in M]          # count c = w + n
                        neg = [-l for l in lits]; tot = ITotalizer(lits=neg, ubound=len(neg), top_id=self.n)
                        self.n = max(self.n, tot.top_id); self.cl += tot.cnf.clauses; m_ = len(lits)
                        # "w >= b - k"  <=>  c >= b + n - k  <=>  #neg <= m_ - (b+n-k)  <=  not rhs[m_-(b+n-k)]
                        def yle(k, rhs=list(tot.rhs), m_=m_):
                            t = b + n - k
                            if t <= 0: return True
                            if t > m_: return False
                            return -rhs[m_ - t]
                        self.Yle[(u, N, s)] = yle
        G = {(): None}
        def g(N, d):
            if d < 0: return False
            if N == (): return True
            return G[N][d] if d <= dmax else True     # only queried with d <= dmax
        for r in range(1, h + 1):
            for N in itertools.combinations(U, r):
                G[N] = [self.new() for _ in range(dmax + 1)]
                for d in range(dmax + 1):
                    for u in N:
                        N0 = tuple(x for x in N if x != u)
                        for s in (1, -1):
                            for a in range(0, d + 2):
                                x = g(N0, a - 1); y = self.Yle[(u, N0, s)](d - a) if d - a >= 0 else False
                                if x is True or y is True: continue
                                c = [-G[N][d]] + [z for z in (x, y) if z is not False]
                                self.cl.append(c)
        self.GU = G[U]
def canon(U, V):
    best = None
    for r in range(V):
        for sgn in (1, -1):
            W = tuple(sorted((sgn * (u - r)) % V for u in U))
            if best is None or W < best: best = W
    return best
def types(V, h): return sorted({canon(U, V) for U in itertools.combinations(range(V), h) if 0 in U})
def best(V, U, dmax=None, radon=False):
    """smallest total deficit D such that all sums can be >= h*b - D; returns (D, time)"""
    h = len(U); dmax = dmax if dmax is not None else h * (h - 1) // 2 + 2
    E = Enc(V, radon); E.demand_lattice(U, dmax); t = time.time()
    s = Cadical153(bootstrap_with=E.cl); D = None
    for d in range(dmax + 1):
        if s.solve(assumptions=[E.GU[d]]): D = d; break
    s.delete(); return D, time.time() - t
if __name__ == "__main__":
    V = int(sys.argv[1]); h = int(sys.argv[2]); b = (V - 3) // 2; t0 = time.time(); out = {}
    for U in types(V, h):
        D, t = best(V, U); out[U] = D; print(f'  V={V} h={h} U={U}: max sum = h*b - {D} = {h*b-D if D is not None else "?"}  ({t:.1f} s)', flush=True)
    ds = [d for d in out.values() if d is not None]
    print(f'V={V} b={b} h={h}: types {len(out)}; pattern-only max = {h*b-min(ds)} (= hb - {min(ds)}); depth law f = {h*b-h*(h-1)//2}; deficits by count: { {d: list(out.values()).count(d) for d in sorted(set(out.values()), key=lambda x: (x is None, x))} }; {time.time()-t0:.0f} s', flush=True)
