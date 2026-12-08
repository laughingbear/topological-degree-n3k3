# P236 (2026-12-07): prefix law with or without GP (argv: V gp|nogp); prefix maxima only. Derived from p234_prefix_law.py.
# Strip k = rows 2k-1, 2k; share b_k = b - k + 1; e_k = S_k - b_k; m strips.
# (i) max of every prefix sum and suffix sum and single strip; (ii) feasibility of every integer profile with sum e = 0 obeying
# prefix law sum_{k<=j} e_k <= m - j and suffix law sum_{k>=j} e_k <= 0 (window e_k >= -3).
# "At least t" on a set of cells = totalizer on the NEGATED literals, one assumption.
# Needs python-sat and the p226/p229/p230 helpers in the same folder. Run: python p234_prefix_law.py [V]
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p230_single_vertex as P
from pysat.solvers import Cadical153
from pysat.card import ITotalizer

def strips(V):
    st = P.staircase(V); m = (max(i for i, _ in st) + 1) // 2
    return [[c for c in st if (c[0] + 1) // 2 == k] for k in range(1, m + 1)]

class Inst:
    def __init__(self, V, gp=True):
        F, eps, var, chi, cl = P.setup(V, gp); cl = list(cl); self.top = len(var); self.L = []; self.n = []
        for cells in strips(V):
            L, self.top = P.sink_vars(cells, chi, eps, self.top, cl); self.L.append(L); self.n.append(len(cells))
        self.so = Cadical153(bootstrap_with=cl); self.tot = {}
    def assume(self, ks, t):
        ks = tuple(ks)
        if ks not in self.tot:
            lits = [-x for k in ks for x in self.L[k]]
            T = ITotalizer(lits=lits, ubound=len(lits), top_id=self.top); self.top = T.top_id
            self.so.append_formula(T.cnf.clauses); self.tot[ks] = T
        T = self.tot[ks]; Ltot = sum(2 * self.n[k] for k in ks); ntot = sum(self.n[k] for k in ks)
        mm = Ltot - (t + ntot)
        if mm >= Ltot: return []
        if mm < 0: return None
        return [-T.rhs[mm]]
    def sat(self, cons):
        a = []
        for ks, t in cons:
            x = self.assume(ks, t)
            if x is None: return False
            a += x
        return self.so.solve(assumptions=a)
    def maxof(self, ks, start):
        if not self.sat([(ks, start)]): return None
        t = start
        while self.sat([(ks, t + 1)]): t += 1
        return t

if __name__ == "__main__":
    V = int(sys.argv[1]); gp = (sys.argv[2] != "nogp") if len(sys.argv) > 2 else True
    t0 = time.time(); b = (V - 3) // 2; I = Inst(V, gp); m = len(I.n); share = [b - k for k in range(m)]
    print(f"V={V} gp={gp} b={b} D={P.D(V)} m={m} shares={share}", flush=True)
    pre = []
    for j in range(1, m + 1):
        ks = list(range(j)); sh = sum(share[:j]); mx = I.maxof(ks, sh)
        pre.append(None if mx is None else mx - sh)
        print(f"  prefix j={j}: max excess = {pre[-1]}  (law: {m - j})  [{time.time()-t0:.0f}s]", flush=True)
    json.dump(dict(V=V, gp=gp, prefix=pre), open(f"p236_V{V}_{'gp' if gp else 'nogp'}.json", "w"))
