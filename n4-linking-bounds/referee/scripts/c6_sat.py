
# c6_sat.py -- step 7(ii): maximum gain of k consecutive columns, rows 1..4, free context; referee's own SAT encoder (python-sat, Cadical)
#  mode R   : the relaxation as read from p247/p295: 3-term GP relations on each 7-set {0,1,2,3,4,c_{t-1},c_t} only;
#             rows 1..3 exact signed sinks; row 4 = +1 iff chi(0,4,c_{t-1},c_t)=+ and beta_{t-1}=+ and beta_t=-, never negative; beta free bits
#  mode FULL: all 3-term GP relations on all points {0..5, c_0..c_k}; rows 1..4 exact signed sinks (a uniform chirotope on 7+k points)
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def perm_sign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s
class Enc:
    def __init__(self): self.var = {}; self.nv = 0; self.cl = []; self.seen = set()
    def new(self): self.nv += 1; return self.nv
    def lit(self, t):
        k = tuple(sorted(t))
        if k not in self.var: self.var[k] = self.new()
        return self.var[k] * perm_sign(t)
    def gp(self, pts):
        pts = sorted(pts)
        for lam in itertools.combinations(pts, 2):
            rest = [x for x in pts if x not in lam]
            for p, q, s, t in itertools.combinations(rest, 4):
                key = (lam, p, q, s, t)
                if key in self.seen: continue
                self.seen.add(key)
                a1, a2, b1, b2, c1, c2 = (self.lit(lam + x) for x in ((p, q), (s, t), (p, s), (q, t), (p, t), (q, s)))
                # products  P1 = a1 a2,  P2 = -(b1 b2),  P3 = c1 c2  must not all be equal
                for sg in (1, -1):
                    for x in (1, -1):
                        for y in (1, -1):
                            for z in (1, -1):
                                # forbid a1 = x, a2 = sg*x, b1 = y, b2 = -sg*y, c1 = z, c2 = sg*z
                                self.cl.append([-x * a1, -sg * x * a2, -y * b1, sg * y * b2, -z * c1, -sg * z * c2])
    def sink(self, G, apex=0):
        """returns (p, n): p -> positive sink, negative sink -> n"""
        g = self.lit(G); subs = [self.lit(G[:a] + (apex,) + G[a + 1:]) for a in range(4)]; p = self.new(); n = self.new()
        self.cl.append([-p, g]); [self.cl.append([-p, -s]) for s in subs]
        self.cl.append([g] + [-s for s in subs] + [n])
        return p, n
def solve_max(k, mode):
    E = Enc(); cols = [10 + t for t in range(k + 1)]; pos = []; neg = []
    if mode == 'FULL': E.gp(list(range(6)) + cols)
    beta = [E.new() for _ in cols]
    for t in range(1, k + 1):
        J, K = cols[t - 1], cols[t]
        if mode == 'R': E.gp([0, 1, 2, 3, 4, J, K])
        for i in (1, 2, 3):
            p, n = E.sink((i, i + 1, J, K)); pos.append(p); neg.append(n)
        if mode == 'R':
            p = E.new(); E.cl += [[-p, E.lit((0, 4, J, K))], [-p, beta[t - 1]], [-p, -beta[t]]]; pos.append(p)
        else:
            p, n = E.sink((4, 5, J, K)); pos.append(p); neg.append(n)
    lits = pos + [-n for n in neg]; res = {}
    def sat_at_least(W):
        enc = CardEnc.atleast(lits, bound=W + len(neg), top_id=E.nv, encoding=EncType.totalizer)
        with Cadical153(bootstrap_with=E.cl + enc.clauses) as so: return so.solve()
    W = 0
    while sat_at_least(W + 1): W += 1
    return W, len(E.var), len(E.cl)
if __name__ == '__main__':
    mode = sys.argv[1]; kmax = int(sys.argv[2]); t0 = time.time()
    for k in range(1, kmax + 1):
        W, nv, ncl = solve_max(k, mode)
        print(f'mode {mode} k={k}: max gain {W} (SAT at {W}, UNSAT at {W + 1}); claimed L_2(k) = {(3 * k + 2) // 2}; chirotope vars {nv}, clauses {ncl}  [{time.time() - t0:.0f}s]', flush=True)
