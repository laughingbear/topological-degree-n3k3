# P453 own library (Fable 5.2, 2026-12-14). Written from the definitions; imports nothing from the package.
# chi: uniform rank-3 chirotope on labels 0..n, chi(012)=+.  Lifting X: uniform rank-4 chirotope on labels + INF,
# X(a,b,c,INF) = chi(a,b,c).  INF is element index N (largest), so "sorted with INF last" is plain sorting.
from itertools import combinations
from math import comb

def psign(t):
    """sign of the permutation sorting tuple t (distinct entries)."""
    s = 1
    t = list(t)
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]:
                s = -s
    return s

def bitpos(a, b, c):
    return comb(c, 3) + comb(b, 2) + a

def mask_to_chi(mask, N):
    return {t: (-1 if (mask >> bitpos(*t)) & 1 else 1) for t in combinations(range(N), 3)}

def chi_to_mask(chi, N):
    m = 0
    for t in combinations(range(N), 3):
        if chi[t] < 0:
            m |= 1 << bitpos(*t)
    return m

def gp_relations(elems, r):
    """all 3-term GP relations of a rank-r chirotope on elems: list of ((A,B),(C,D),(E,F)) with signs, meaning
    s1*chi(A)chi(B), s2*chi(C)chi(D), s3*chi(E)chi(F) are not all equal... returned as list of 3 (sign, setA, setB)."""
    rels = []
    for tau in combinations(elems, r - 2):
        rest = [e for e in elems if e not in tau]
        for a, b, c, d in combinations(rest, 4):
            def term(x, y, z, w, sg):
                A = tau + (x, y); B = tau + (z, w)
                return (sg * psign(A) * psign(B), tuple(sorted(A)), tuple(sorted(B)))
            rels.append((term(a, b, c, d, 1), term(a, c, b, d, -1), term(a, d, b, c, 1)))
    return rels

def is_chirotope(val, elems, r):
    """val: dict sorted r-tuple -> +-1. Checks all 3-term GP relations."""
    for rel in gp_relations(elems, r):
        s = {sg * val[A] * val[B] for sg, A, B in rel}
        if len(s) == 1:
            return False
    return True

def cross(chi, S):
    a, b, c, d = sorted(S)
    v = (chi[(b, c, d)], -chi[(a, c, d)], chi[(a, b, d)], -chi[(a, b, c)])
    return v[0] == v[1] == v[2] == v[3]

def tau(chi, X, t):
    """tau(w,x,y,z) = X(w,x,y,z) * [crossing]; 0 on repeated labels. X: dict sorted 4-tuple of labels -> +-1."""
    if len(set(t)) < 4:
        return 0
    S = tuple(sorted(t))
    if not cross(chi, S):
        return 0
    return psign(t) * X[S]

def m5(X, t):
    """degree of the boundary of the 5-simplex cone on ordered tuple t: +-1 iff totally cyclic."""
    if len(set(t)) < 5:
        return 0
    F = tuple(sorted(t))
    s = [(-1) ** k * X[F[:k] + F[k + 1:]] for k in range(5)]
    if all(x == s[0] for x in s):
        return s[0] * psign(t)
    return 0

def path_pairs(vs):
    out = []
    for p in range(1, len(vs)):
        for q in range(p + 2, len(vs)):
            out.append((vs[p - 1], vs[p], vs[q - 1], vs[q]))
    return out

def Xpath(chi, X, vs):
    return sum(tau(chi, X, S) for S in path_pairs(vs))

def D2(chi, X, n):
    full = list(range(n + 1))
    base = Xpath(chi, X, full)
    return [base - Xpath(chi, X, [v for v in full if v not in (l, l + 1)]) for l in range(n)]

def Bn(n):
    return (n - 1) ** 2 // 4

def conic(N, t):
    """C_t: order = [0..2t] + [n..2t+1]; x[label] = position; g_i = (-1)^i (1,x,x^2); normalised chi(012)=+."""
    n = N - 1
    order = list(range(2 * t + 1)) + list(range(n, 2 * t, -1))
    x = {lab: pos for pos, lab in enumerate(order)}
    chi = {}
    for a, b, c in combinations(range(N), 3):
        vand = (x[b] - x[a]) * (x[c] - x[a]) * (x[c] - x[b])
        chi[(a, b, c)] = (1 if vand > 0 else -1) * (-1) ** (a + b + c)
    if chi[(0, 1, 2)] < 0:
        chi = {k: -v for k, v in chi.items()}
    return chi

# ---------- SAT side ----------
class Enc:
    """chirotope chi on N labels (free or fixed) + k liftings; truth-table GP clauses."""
    def __init__(self, N, k=1, chi=None, rank3_gp=True):
        self.N = N; self.k = k; self.nv = 0; self.cl = []
        self.tv = {t: self.new() for t in combinations(range(N), 3)}
        self.cl.append([self.tv[(0, 1, 2)]])
        self.xv = [{S: self.new() for S in combinations(range(N), 4)} for _ in range(k)]
        INF = N
        if chi is not None:
            for t, v in chi.items():
                self.cl.append([self.tv[t] if v > 0 else -self.tv[t]])
        def var(j, S):
            return self.tv[S[:3]] if S[3] == INF else self.xv[j][S]
        if rank3_gp:
            for rel in gp_relations(tuple(range(N)), 3):
                self._gp([(sg, self.tv[A], self.tv[B]) for sg, A, B in rel])
        for j in range(k):
            for rel in gp_relations(tuple(range(N + 1)), 4):
                if all(INF in A and INF in B for sg, A, B in rel):
                    continue  # pure rank-3 relation, done above
                self._gp([(sg, var(j, A), var(j, B)) for sg, A, B in rel])
        self._cs = {}; self._pq = {}
    def new(self):
        self.nv += 1; return self.nv
    def _gp(self, terms):
        vs = sorted({v for _, a, b in terms for v in (a, b)})
        idx = {v: i for i, v in enumerate(vs)}
        for bits in range(1 << len(vs)):
            val = lambda v: 1 if (bits >> idx[v]) & 1 else -1
            s = {sg * val(a) * val(b) for sg, a, b in terms}
            if len(s) == 1:
                self.cl.append([(-v if (bits >> idx[v]) & 1 else v) for v in vs])
    def csel(self, S):
        """variable true iff 4-set S (labels) is crossing in chi."""
        S = tuple(sorted(S))
        if S in self._cs:
            return self._cs[S]
        a, b, c, d = S
        l1, l2, l3, l4 = self.tv[(b, c, d)], -self.tv[(a, c, d)], self.tv[(a, b, d)], -self.tv[(a, b, c)]
        z = self.new()
        # z <-> (l1=l2=l3=l4)
        p = self.new(); q = self.new()   # p = all true, q = all false
        for l in (l1, l2, l3, l4):
            self.cl.append([-p, l]); self.cl.append([-q, -l])
        self.cl.append([p, -l1, -l2, -l3, -l4]); self.cl.append([q, l1, l2, l3, l4])
        self.cl.append([-z, p, q]); self.cl.append([z, -p]); self.cl.append([z, -q])
        self._cs[S] = z
        return z
    def pq(self, j, S):
        """(P,Q): P = cross & X+, Q = cross & X-  for lifting j, sorted 4-set S."""
        S = tuple(sorted(S)); key = (j, S)
        if key in self._pq:
            return self._pq[key]
        c = self.csel(S); x = self.xv[j][S]
        P = self.new(); Q = self.new()
        self.cl += [[-P, c], [-P, x], [P, -c, -x], [-Q, c], [-Q, -x], [Q, -c, x]]
        self._pq[key] = (P, Q)
        return P, Q
    def lin_ge(self, j, coef, k):
        """sum_S coef[S]*tau_sorted(S) >= k, coef: dict sorted4set -> int (tau_sorted = X(S)[cross])."""
        from pysat.card import CardEnc, EncType
        lits = []; const = 0
        for S, w in coef.items():
            if w == 0: continue
            P, Q = self.pq(j, S)
            # w*(P - Q);  for w>0: w*P + w*(1-Q) - w ; for w<0: |w|*Q + |w|*(1-P) - |w|
            if w > 0:
                lits += [P] * w + [-Q] * w
            else:
                lits += [Q] * (-w) + [-P] * (-w)
            const += abs(w)
        need = k + const
        if need <= 0:
            return
        if need > len(lits):
            self.cl.append([]); return
        cnf = CardEnc.atleast(lits=lits, bound=need, top_id=self.nv, encoding=EncType.totalizer)
        self.nv = max(self.nv, cnf.nv)
        self.cl += cnf.clauses
    def solve(self, solver='cadical153', assumptions=()):
        from pysat.solvers import Solver
        with Solver(name=solver, bootstrap_with=self.cl) as s:
            ok = s.solve(assumptions=list(assumptions))
            return (ok, s.get_model() if ok else None)
    def decode(self, model):
        ms = set(l for l in model if l > 0)
        chi = {t: (1 if v in ms else -1) for t, v in self.tv.items()}
        Xs = [{S: (1 if v in ms else -1) for S, v in xv.items()} for xv in self.xv]
        return chi, Xs

def path_coef(vs, sign=1, coef=None):
    """coefficients (on sorted 4-sets, in tau_sorted units) of sign * X(path vs)."""
    coef = {} if coef is None else coef
    for S in path_pairs(vs):
        T = tuple(sorted(S))
        coef[T] = coef.get(T, 0) + sign * psign(S)
    return coef

def d2_coef(n, l, coef=None, w=1):
    full = list(range(n + 1))
    coef = path_coef(full, w, coef)
    return path_coef([v for v in full if v not in (l, l + 1)], -w, coef)

def lifting_ok(chi, X, N):
    val = dict(X)
    for t, v in chi.items():
        val[t + (N,)] = v
    return is_chirotope(val, tuple(range(N + 1)), 4)
