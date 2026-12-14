"""p442lib.py (Fable, P442): helpers for the C_max step at the lifting level.
Fixed-chi exact maxima: p439lib.Inst (batch-23 referee's own_om.Enc + RC2), unchanged.
New: class Joint = chirotope FREE on labels 0..N-1 (+ inf = N) with k independent liftings sharing chi, crossing selectors, and
cardinality constraints on sums of lifted signs over crossing pairs.  Conventions as own_om: variable true <=> sign +1 of the sorted
tuple; inf last, so the 4-set (a,b,c,inf) IS chi(a,b,c).  term of a crossing pair = +1 iff its lifted 4-set variable is true."""
import sys, os, itertools, json, time, random
from math import comb
PK = os.environ.get('P442_PK', '/home/claude/p442_pkg/p442-package')
for d in ('code/referee-batch23', 'code/p439_inputs/referee-batch17-code', 'code/p439'):
    sys.path.insert(0, os.path.join(PK, d))
from p439lib import Inst, B, X_form, crossings, chi_from_G, chi_from_string, sub_form, add_form, evalf
from own_om import Enc, gp_check_full, crossing_sets, chi_from_mask, restrict, psign
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def tau(n): return B(n) + n - 2
def pairs(N): return [(i, j) for i in range(1, N) for j in range(i + 2, N)]
def dom(i, j): return (i - 1, i, j - 1, j)
def to_mask(chi, N):
    m = 0
    for (a, b, c), s in chi.items():
        if s < 0: m |= 1 << (comb(c, 3) + comb(b, 2) + a)
    return hex(m)

# ---------------- rank-3 GP (for walks)
def g3(chi, t): return psign(t) * chi[tuple(sorted(t))]
def gp_rel_ok(chi, x, a, b, c, d):
    t1 = g3(chi, (x, a, b)) * g3(chi, (x, c, d)); t2 = -g3(chi, (x, a, c)) * g3(chi, (x, b, d)); t3 = g3(chi, (x, a, d)) * g3(chi, (x, b, c))
    return not (t1 == t2 == t3)
def gp_ok_through(chi, N, t):
    for x in t:
        p, q = [y for y in t if y != x]
        rest = [y for y in range(N) if y not in t]
        for r, s in itertools.combinations(rest, 2):
            a, b, c, d = sorted((p, q, r, s))
            if not gp_rel_ok(chi, x, a, b, c, d): return False
    return True
def gp_ok_all(chi, N):
    for x in range(N):
        rest = [y for y in range(N) if y != x]
        for a, b, c, d in itertools.combinations(rest, 4):
            if not gp_rel_ok(chi, x, a, b, c, d): return False
    return True

# ---------------- fixed-chi quantities (exact, RC2)
def omax(N, chi, f):
    if not f: return 0
    v, _ = Inst(N, chi).maximise(f); return v
def quantities(N, chi):
    """exact lifting-level Phi, l_L, l_R, corner data of the path 0..N-1 on chi"""
    n = N - 1; cr = crossing_sets(N, chi); full = {S: 1 for S in cr.values()}
    EL = {S: 1 for S in full if S[0] <= 1}; ER = {S: 1 for S in full if S[3] >= n - 1}
    corner = [p for p in ((1, n - 1), (1, n), (2, n - 1), (2, n)) if p in cr]; c = len(corner)
    return dict(U=len(full), aL=len(EL), aR=len(ER), phi=omax(N, chi, full), lL=omax(N, chi, EL), lR=omax(N, chi, ER), c=c,
                kappa=(c if c <= 3 else 2), corner=corner)
def minor(chi, labels): return restrict(chi, labels)

# ---------------- joint encoder
class Joint:
    def __init__(self, N, k=1, fix012=True, chi=None):
        self.N, self.k, self.nv, self.cl = N, k, 0, []
        self.v3 = {t: self.new() for t in itertools.combinations(range(N), 3)}
        self.v4 = [{S: self.new() for S in itertools.combinations(range(N), 4)} for _ in range(k)]
        self.prod = {}; self.cr = {}; self.pq = {}
        self._gp()
        if chi is not None: self.cl += [[v if chi[t] > 0 else -v] for t, v in self.v3.items()]
        elif fix012: self.cl.append([self.v3[(0, 1, 2)]])
    def new(self): self.nv += 1; return self.nv
    def var(self, c, S):
        S = tuple(sorted(S)); return self.v3[S[:3]] if S[3] == self.N else self.v4[c][S]
    def xn(self, u, v):
        """p <-> (u == v)"""
        key = (u, v) if u < v else (v, u)
        if key not in self.prod:
            p = self.new(); self.prod[key] = p
            self.cl += [[-p, -u, v], [-p, u, -v], [p, u, v], [p, -u, -v]]
        return self.prod[key]
    def _gp(self):
        N = self.N; E = range(N + 1); seen = set()
        for c in range(max(1, self.k)):
            for x, y in itertools.combinations(E, 2):
                pure = (y == N)
                if pure and c > 0: continue
                if self.k == 0 and not pure: continue
                rest = [e for e in E if e not in (x, y)]
                for a, b, cc, d in itertools.combinations(rest, 4):
                    lits = []
                    for e, t1, t2 in ((+1, (x, y, a, b), (x, y, cc, d)), (-1, (x, y, a, cc), (x, y, b, d)), (+1, (x, y, a, d), (x, y, b, cc))):
                        c0 = e * psign(t1) * psign(t2); p = self.xn(self.var(c, t1), self.var(c, t2))
                        lits.append(p if c0 > 0 else -p)
                    self.cl.append([-l for l in lits]); self.cl.append(list(lits))
    def cross(self, i, j):
        """selector: pair (i,j) crosses (own_om.crossing_sets rule)"""
        if (i, j) not in self.cr:
            a, b, c, d = dom(i, j); v = self.v3
            ps = [self.xn(v[(b, c, d)], v[(a, c, d)]), self.xn(v[(a, c, d)], v[(a, b, d)]), self.xn(v[(a, b, d)], v[(a, b, c)])]
            s = self.new(); self.cr[(i, j)] = s
            self.cl += [[-s, -p] for p in ps] + [[s] + ps]
        return self.cr[(i, j)]
    def PQ(self, c, i, j):
        """P <-> cross & lifted +   ;   Q <-> (not cross) or lifted +     (term = P + Q - 1  in {-1,0,1})"""
        if (c, i, j) not in self.pq:
            s = self.cross(i, j); x = self.v4[c][dom(i, j)]; P = self.new(); Q = self.new()
            self.cl += [[-P, s], [-P, x], [P, -s, -x], [-Q, -s, x], [Q, s], [Q, -x]]
            self.pq[(c, i, j)] = (P, Q)
        return self.pq[(c, i, j)]
    def ge(self, c, prs, k):
        """lifting c: sum over the crossing pairs among prs of the lifted sign >= k"""
        prs = list(prs); lits = []
        for (i, j) in prs: lits += list(self.PQ(c, i, j))
        need = k + len(prs)
        if need <= 0: return
        if need > len(lits): self.cl.append([]); return
        enc = CardEnc.atleast(lits=lits, bound=need, top_id=self.nv, encoding=EncType.totalizer)
        self.nv = max(self.nv, enc.nv); self.cl += enc.clauses
    def count_cross_ge(self, prs, k):
        lits = [self.cross(i, j) for (i, j) in prs]
        if k <= 0: return
        if k > len(lits): self.cl.append([]); return
        enc = CardEnc.atleast(lits=lits, bound=k, top_id=self.nv, encoding=EncType.totalizer)
        self.nv = max(self.nv, enc.nv); self.cl += enc.clauses
    def solve(self, name='cadical153', assumptions=()):
        with Solver(name=name, bootstrap_with=self.cl) as s:
            r = s.solve(assumptions=list(assumptions)); m = s.get_model() if r else None
        return r, m
    def chi_of(self, model):
        ms = set(l for l in model if l > 0); return {t: (1 if v in ms else -1) for t, v in self.v3.items()}
    def lift_of(self, model, c):
        ms = set(l for l in model if l > 0); return {S: (1 if v in ms else -1) for S, v in self.v4[c].items()}

def bandL(N): return [(i, j) for (i, j) in pairs(N) if i <= 2]
def bandR(N): return [(i, j) for (i, j) in pairs(N) if j >= N - 2]
def corners(N): n = N - 1; return [(1, n - 1), (1, n), (2, n - 1), (2, n)]

def check_model(N, chi, lift):
    """direct check: chi + lift is a rank-4 chirotope on 0..N (all 3-term GP)"""
    val = dict(lift)
    for t, s in chi.items(): val[t + (N,)] = s
    return gp_check_full(N, val)
def val_sum(N, chi, lift, prs):
    cr = crossing_sets(N, chi); return sum(lift[dom(i, j)] for (i, j) in prs if (i, j) in cr)

def jlog(path, rec):
    with open(path, 'a') as f: f.write(json.dumps(rec) + '\n')
