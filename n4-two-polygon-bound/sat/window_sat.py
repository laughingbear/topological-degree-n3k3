"""P529 (UNREVIEWED): window maxima mu(k,k') for the two-polygon bound.
Labels 0..k = path y_0..y_k (edges e_i = (y_i, y_{i+1})), k+1..k+k'+1 = path x'_0..x'_{k'}, last label = u.
M(e,e') = s if all four u-substituted signs equal s (u in cone) or all equal -s (-u in cone), else 0.
SAT(K) <=> some uniform rank-4 chirotope (3-term GP) has Sum M >= K.
Usage: python3 window_sat.py k kp K [dump]
"""
import sys, time, hashlib
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from twopoly_sat import Enc as BaseEnc, det4, sgn


class WEnc(BaseEnc):
    def __init__(self, k, kp):
        self.k, self.kp = k, kp
        super().__init__(k + 1, kp + 1)  # L = k+1 labels, Lp = kp+1 labels (paths, not cycles)

    def edges(self):
        c = [(i, i + 1) for i in range(self.k)]
        cp = [(self.L + j, self.L + j + 1) for j in range(self.kp)]
        return c, cp

    def cross(self):
        c, cp = self.edges()
        self.pos, self.neg = [], []
        for (a, b) in c:
            for (x, y) in cp:
                Q = (a, b, x, y)
                for sval in (1, -1):          # s value
                    for uval in (1, -1):      # common value of the four substituted signs
                        conds = [self.lit(Q, sval)]
                        for p in range(4):
                            t = list(Q); t[p] = self.u
                            conds.append(self.lit(tuple(t), uval))
                        v = self.pool.id(("m", Q, sval, uval))
                        if sval == 1:
                            self.pos.append(v)
                            for cl in conds:
                                self.clauses.append([-v, cl])
                        else:
                            self.neg.append(v)
                            self.clauses.append([-cl for cl in conds] + [v])


def real_window(P, k, kp):
    u = P[-1]; L = k + 1; tot = 0
    for i in range(k):
        for j in range(kp):
            Q = [P[i], P[i + 1], P[L + j], P[L + j + 1]]
            D = sgn(det4(*Q))
            subs = [sgn(det4(*[u if q == p else Q[q] for q in range(4)])) for p in range(4)]
            if all(x == subs[0] for x in subs):
                tot += D
    return tot


if __name__ == "__main__":
    k, kp, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    if len(sys.argv) > 4 and sys.argv[4] == "validate":
        import random
        rng = random.Random(3); e = WEnc(k, kp); e.gp(); e.cross(); base = list(e.clauses); bad = 0; hist = {}
        for it in range(int(sys.argv[5])):
            while True:
                P = [tuple(rng.randint(-10**4, 10**4) for _ in range(4)) for _ in range(k + kp + 3)]
                if all(det4(*[P[i] for i in S]) != 0 for S in e.subs):
                    break
            val = real_window(P, k, kp); hist[val] = hist.get(val, 0) + 1
            units = [[e.vid[S] if det4(*[P[i] for i in S]) > 0 else -e.vid[S]] for S in e.subs]
            for KK, expect in ((val, True), (val + 1, False)):
                with Solver(name="cadical153", bootstrap_with=base + e.card(KK) + units) as s:
                    if s.solve() != expect:
                        bad += 1; print("MISMATCH", val, KK)
        print("validate window", k, kp, "mismatches", bad, dict(sorted(hist.items())))
        sys.exit()
    t0 = time.time()
    e = WEnc(k, kp); cls = e.build(K)
    if len(sys.argv) > 4 and sys.argv[4] == "dump":
        s = "p cnf %d %d\n" % (e.pool.top, len(cls)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)
        fn = f"window_{k}_{kp}_K{K}.cnf"; open(fn, "w").write(s)
        print(fn, hashlib.sha256(s.encode()).hexdigest()); sys.exit()
    print("window", k, kp, "K", K, "vars", e.pool.top, "clauses", len(cls), flush=True)
    with Solver(name="cadical153", bootstrap_with=cls) as s:
        r = s.solve()
        print("RESULT", "SAT" if r else "UNSAT", round(time.time() - t0, 1), "s", flush=True)
