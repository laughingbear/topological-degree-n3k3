# P303: mechanical check of the PROOF SKELETON of the gap lemma (interior case).  Only these relations are allowed:
#   T1: all GP relations of the 6-set {0, i, i+1, i+2, c, c+1}   (triple below the upper sink)   - step (a)
#   T2: all GP relations of the 6-set {0, i2-1, i2, i2+1, c, c+1} (triple around the lower sink) - step (b)
#   PL: relations with sigma = {0, c2} on four points of V + {c1} or of V + {c3}, V = {i, i+1, i+2, i2-1, i2, i2+1}   - the planar step
# plus sink facts of columns 1-2 on rows i..i+2, i2-1..i2 and "rows i+1, i2-1 of column 3 are not negative sinks".
# Reports: UNSAT? refuted by propagation alone? by one split on chi(0, i+2, i2, c2)?
import sys, itertools, time
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F
def skeleton(R, order, i, i2):
    A, B = P.checker(R); first, second = (A, B) if order == "AB" else (B, A); c0 = R + 2; c1, c2, c3 = c0 + 1, c0 + 2, c0 + 3
    T1 = {0, i, i+1, i+2}; T2 = {0, i2-1, i2, i2+1}; V = {i, i+1, i+2, i2-1, i2, i2+1}; cols = {c0, c1, c2, c3}
    def keep(it):
        if it[0] == 'GP':
            S = set(it[2] + it[3]); rowsS = S - cols
            if rowsS <= T1 or rowsS <= T2: return True
            return set(it[2]) == {0, c2} and (set(it[3]) - {c1, c3}) <= V and len(set(it[3]) & {c1, c3}) <= 1
        if it[1] == 2: return it[0] == 'nonneg' and it[2] in (i+1, i2-1)
        return True
    c0_, var, lit, f = F.setup(R); items = [it for it in F.all_items(R, first, second, True) if keep(it)]
    cl = [c for it in items for c in F.item_clauses(R, first, second, lit, c0, it)]
    so = Cadical153(bootstrap_with=cl); ass = F.assumptions(R, first, second, [i, i2], lit, c0)
    up = not so.propagate(assumptions=ass)[0]; sp = lit((0, i+2, i2, c2))
    split = all(not so.propagate(assumptions=ass + [s * sp])[0] for s in (1, -1)); unsat = not so.solve(assumptions=ass); so.delete()
    ngp = sum(1 for it in items if it[0] == 'GP')
    print(f"R={R} {order} gap ({i},{i2}): {ngp} allowed relations; UNSAT={unsat}; propagation alone={up}; one split on chi(0,{i+2},{i2},c2)={split}", flush=True)
if __name__ == "__main__":
    for a in sys.argv[1:]:
        R, order, i, i2 = a.split(':'); skeleton(int(R), order, int(i), int(i2))
