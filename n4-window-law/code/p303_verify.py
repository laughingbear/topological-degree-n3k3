# P303 verification (real 3-column system, F_R + two P293 sets; both column orders).  Usage: python3 p303_verify.py R [R ...]
#  V1  GAP LEMMA (form A), SAT level: full, full, then + sinks at rows i < i2 of column 3 with rows i+1 and i2-1 not negative sinks: UNSAT
#  V3  steps (a), (b): derived by DIRECT unit propagation (goal literal among the propagated literals; fresh Cadical, never solve() first)
#  V4  how each gap is refuted: 'UP' (propagation alone) or the list of single signs chi(0,x,y,c2) whose two cases both propagate out
import sys, itertools, time, json
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F
def clauses(R, first, second):
    c0, var, lit, f = F.setup(R); items = [it for it in F.all_items(R, first, second, True) if not (it[0] == 'nonneg' and it[1] == 2)]
    return [c for it in items for c in F.item_clauses(R, first, second, lit, c0, it)], lit, f, c0
def nonneg(lit, c0, r): G, subs = F.cellsubs(r, c0 + 2); return [lit(G)] + [-lit(x) for x in subs]
def run(R):
    A, B = P.checker(R); res = {"R": R}
    for name, first, second, par in (("AB", A, B, 0), ("BA", B, A, 1)):
        t = time.time(); cl, lit, f, c0 = clauses(R, first, second); c2, c3 = c0 + 2, c0 + 3; rows = [i for i in range(1, R+1) if i % 2 == par]
        steps = {}
        for i in rows:
            for step, nb, tgt, sgn in (("a", i+1, i+2, -1), ("b", i-1, i-1, +1)):
                if not (1 <= nb <= R): continue
                so = Cadical153(bootstrap_with=cl + [nonneg(lit, c0, nb)])
                ok, props = so.propagate(assumptions=F.assumptions(R, first, second, [i], lit, c0)); so.delete()
                steps[f"{step}{i}"] = bool(ok and (lit((0, tgt, c2, c3)) * sgn) in props)
        gaps = {}
        for i, i2 in itertools.combinations(rows, 2):
            base = cl + [nonneg(lit, c0, i+1), nonneg(lit, c0, i2-1)]; ass = F.assumptions(R, first, second, [i, i2], lit, c0)
            so = Cadical153(bootstrap_with=base); ok, _ = so.propagate(assumptions=ass)
            if not ok: how = "UP"
            else:
                how = [f"{x},{y}" for x, y in itertools.combinations(range(1, R+2), 2)
                       if all(not so.propagate(assumptions=ass + [s * lit((0, x, y, c2))])[0] for s in (1, -1))]
            unsat = not so.solve(assumptions=ass); so.delete(); gaps[f"{i},{i2}"] = (unsat, how)
        res[name] = {"steps": steps, "gaps": gaps}
        print(f"R={R} order {name} [{time.time()-t:.0f}s]")
        print("   steps derived by direct propagation:", ' '.join(f"{k}:{'yes' if v else 'NO'}" for k, v in steps.items()))
        print("   gap lemma UNSAT for all pairs:", all(u for u, h in gaps.values()), f"({len(gaps)} pairs)")
        for k, (u, h) in gaps.items(): print(f"     ({k}): {'UNSAT' if u else 'SAT!'}; {'propagation alone' if h == 'UP' else 'one split on [x,y], (x,y) in ' + ' '.join(h)}")
    json.dump(res, open(f"p303_verify_R{R}.json", "w"))
if __name__ == "__main__":
    for a in sys.argv[1:]: run(int(a))
