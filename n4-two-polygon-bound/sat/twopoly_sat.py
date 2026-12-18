"""P526 (UNREVIEWED): chirotope-level SAT for the two-polygon bound (B).
Labels 0..L-1 = cycle c, L..L+L'-1 = cycle c', label n = u. Uniform rank-4 chirotope on n+1 labels,
3-term Grassmann-Pluecker relations. Cross term for edges e=(a,b) of c, e'=(x,y) of c':
  t = s * [u in int cone(a,b,x,y)], s = chi(a,b,x,y); in cone <=> chi(Q with slot p := u) = s for p = 0..3.
pos_e -> (term = +1);  (term = -1) -> neg_e;  sum(pos) + sum(not neg) >= K + L*L'.
SAT  => some uniform chirotope has cross sum >= K;  UNSAT => none (so every real configuration has sum < K).
Usage: python3 twopoly_sat.py L Lp K [validate N]
"""
import sys, time, hashlib, random
from itertools import combinations, product
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def perm_sign(seq):
    seq = list(seq); s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s


class Enc:
    def __init__(self, L, Lp):
        self.L, self.Lp = L, Lp
        self.n = L + Lp
        self.N = self.n + 1          # labels incl. u = self.n
        self.u = self.n
        self.subs = list(combinations(range(self.N), 4))
        self.pool = IDPool()
        self.vid = {S: self.pool.id(("chi",) + S) for S in self.subs}
        self.clauses = []

    def lit(self, tup, want):
        S = tuple(sorted(tup))
        s = perm_sign([S.index(t) for t in tup])
        return self.vid[S] if s * want == 1 else -self.vid[S]

    def gp(self):
        N = self.N
        for a, b in combinations(range(N), 2):
            rest = [t for t in range(N) if t not in (a, b)]
            for x1, x2, x3, x4 in combinations(rest, 4):
                terms = [((a, b, x1, x2), (a, b, x3, x4), 1),
                         ((a, b, x1, x3), (a, b, x2, x4), -1),
                         ((a, b, x1, x4), (a, b, x2, x3), 1)]
                for e in (1, -1):
                    opts = []
                    for p, q, c in terms:
                        o = []
                        for vp in (1, -1):
                            vq = e * c * vp
                            o.append((self.lit(p, vp), self.lit(q, vq)))
                        opts.append(o)
                    for (l1, l2), (l3, l4), (l5, l6) in product(*opts):
                        self.clauses.append([-l1, -l2, -l3, -l4, -l5, -l6])

    def edges(self):
        c = [(i, (i + 1) % self.L) for i in range(self.L)]
        cp = [(self.L + j, self.L + (j + 1) % self.Lp) for j in range(self.Lp)]
        return c, cp

    def cross(self):
        c, cp = self.edges()
        self.pos, self.neg = [], []
        for (a, b) in c:
            for (x, y) in cp:
                Q = (a, b, x, y)
                pv = self.pool.id(("pos", Q)); nv = self.pool.id(("neg", Q))
                self.pos.append(pv); self.neg.append(nv)
                for want, var in ((1, pv), (-1, nv)):
                    conds = [self.lit(Q, want)]
                    for p in range(4):
                        t = list(Q); t[p] = self.u
                        conds.append(self.lit(tuple(t), want))
                    if want == 1:
                        for cl in conds:                 # pos -> all conds
                            self.clauses.append([-var, cl])
                    else:
                        self.clauses.append([-cl for cl in conds] + [var])   # all conds -> neg

    def card(self, K):
        lits = self.pos + [-v for v in self.neg]
        tot = K + len(self.pos)
        cnf = CardEnc.atleast(lits=lits, bound=tot, vpool=self.pool, encoding=EncType.seqcounter)
        return cnf.clauses

    def build(self, K, with_gp=True):
        if with_gp:
            self.gp()
        self.cross()
        self.cardcl = self.card(K)
        return self.clauses + self.cardcl


# --- exact real evaluation for validation ---
def det4(a, b, c, d):
    m = [a, b, c, d]
    def d3(r0, r1, r2):
        return r0[0]*(r1[1]*r2[2]-r1[2]*r2[1]) - r0[1]*(r1[0]*r2[2]-r1[2]*r2[0]) + r0[2]*(r1[0]*r2[1]-r1[1]*r2[0])
    return sum((-1)**j * m[0][j] * d3(*[[m[i][k] for k in range(4) if k != j] for i in range(1, 4)]) for j in range(4))


def sgn(x):
    return (x > 0) - (x < 0)


def real_cross(P, L, Lp):
    """P includes u as last point."""
    u = P[-1]; tot = 0
    c = [(i, (i + 1) % L) for i in range(L)]
    cp = [(L + j, L + (j + 1) % Lp) for j in range(Lp)]
    for a, b in c:
        for x, y in cp:
            Q = [P[a], P[b], P[x], P[y]]; D = sgn(det4(*Q))
            ok = all(sgn(det4(*[u if k == p else Q[k] for k in range(4)])) == D for p in range(4))
            if ok:
                tot += D
    return tot


if __name__ == "__main__":
    L, Lp, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    if len(sys.argv) > 4 and sys.argv[4] == "validate":
        Nval = int(sys.argv[5]); rng = random.Random(1); bad = 0; hist = {}
        e = Enc(L, Lp); e.gp(); e.cross(); base = list(e.clauses)
        for it in range(Nval):
            while True:
                P = [tuple(rng.randint(-10**4, 10**4) for _ in range(4)) for _ in range(L + Lp + 1)]
                if all(det4(*[P[i] for i in S]) != 0 for S in e.subs):
                    break
            val = real_cross(P, L, Lp); hist[val] = hist.get(val, 0) + 1
            units = [[e.vid[S] if det4(*[P[i] for i in S]) > 0 else -e.vid[S]] for S in e.subs]
            for KK, expect in ((val, True), (val + 1, False)):
                cc = e.card(KK)
                with Solver(name="cadical153", bootstrap_with=base + cc + units) as s:
                    r = s.solve()
                if r != expect:
                    bad += 1; print("MISMATCH", val, KK, r)
        print("validation", L, Lp, "configs", Nval, "mismatches", bad, "real cross values", dict(sorted(hist.items())))
        sys.exit()
    t0 = time.time()
    e = Enc(L, Lp); cls = e.build(K)
    h = hashlib.sha256(("\n".join(" ".join(map(str, c)) for c in cls)).encode()).hexdigest()
    print("L", L, "Lp", Lp, "K", K, "vars", e.pool.top, "clauses", len(cls), "sha", h[:16], "build", round(time.time() - t0, 1), "s", flush=True)
    with Solver(name="cadical153", bootstrap_with=cls) as s:
        r = s.solve()
        print("RESULT", "SAT" if r else "UNSAT", "solve", round(time.time() - t0, 1), "s", flush=True)
        if r:
            m = set(x for x in s.get_model() if x > 0)
            chi = {S: (1 if e.vid[S] in m else -1) for S in e.subs}
            npos = sum(1 for v in e.pos if v in m); nneg = sum(1 for v in e.neg if v in m)
            print("model pos", npos, "neg", nneg)
            import json
            json.dump({"L": L, "Lp": Lp, "K": K, "chi": {",".join(map(str, S)): v for S, v in chi.items()}},
                      open(f"model_{L}_{Lp}_K{K}.json", "w"))
