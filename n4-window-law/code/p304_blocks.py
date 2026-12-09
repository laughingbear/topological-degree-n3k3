# P304: the INDUCTIVE proof of the end pairs (A B; upper sink a = i, b = i+2; lower sink q = 2j, p = 2j-1), checked block by block.
# Every block is a unit-propagation implication (fresh Cadical, propagate only) that may use ONLY the relations whose row vertices lie
# in the block's own label sets, the hypotheses "columns 1-2 are A, B" (sink signs; 'not a negative sink' only for rows inside the block),
# and the listed input signs.
#   TOP(i)      : + sink (i,c2), row i+1 of column 3 not a - sink
#                 =>  chi(0,b,c2,c3) = -1, chi(0,a,b,c2) = +1, chi(a,b,c1,c2) = -1, chi(a,b,c2,c3) = +1, chi(b,b+1,c1,c2) = +1
#   WALK(b,x)   : chi(x,x+1,c1,c2) = +1 and chi(b,x+1,c1,c2) = +1   (x even, b <= x <= 2j-4; NO column-3 information)
#                 =>  chi(x+2,x+3,c1,c2) = +1 and chi(b,x+3,c1,c2) = +1
#   BOTTOM(i)   : + sinks (i,c2), (2j,c2), row 2j-1 of column 3 not a - sink, the five TOP outputs, the WALK outputs at x = 2j-2,
#                 and the case chi(0,b,q,c2) = -1   =>  contradiction
#   PLUS(i)     : the case chi(0,b,q,c2) = +1 with chi(0,b,c2,c3) = -1, chi(0,a,b,c2) = +1  =>  contradiction (planar, section 3)
import sys, itertools
from pysat.solvers import Cadical153
import p302_patterns as P, p303_farpair as F
MIRROR = [False]   # True: apply the reflection x -> 2j+2-x (0 fixed; row r -> row 2j+1-r; chi -> -chi) = the B A version of every block
def block(R, labelsets, sinks3, nonneg3, units, goals, fact_rows):
    A, B = P.checker(R); c0, var, lit, f = F.setup(R); cols = {c0, c0+1, c0+2, c0+3}
    if MIRROR[0]:
        pi = lambda v: v if (v == 0 or v >= c0) else R + 2 - v; A, B = B, A
        labelsets = [set(pi(v) for v in L) for L in labelsets]; sinks3 = [R + 1 - r for r in sinks3]; nonneg3 = [R + 1 - r for r in nonneg3]
        fact_rows = [R + 1 - r for r in fact_rows]; mu = lambda U: [(tuple(pi(v) for v in T), -s) for T, s in U]
        units = mu(units); goals = None if goals is None else mu(goals)
    items = []
    for it in F.all_items(R, A, B, True):
        if it[0] == 'GP':
            if any((set(it[2] + it[3]) - cols) <= L for L in labelsets): items.append(it)
        elif it[1] != 2 and it[2] in fact_rows: items.append(it)
    cl = [c for it in items for c in F.item_clauses(R, A, B, lit, c0, it)]
    cl += [F.item_clauses(R, A, B, lit, c0, ('nonneg', 2, r))[0] for r in nonneg3]
    ass = F.assumptions(R, A, B, sinks3, lit, c0) + [lit(T) * s for T, s in units]
    so = Cadical153(bootstrap_with=cl); ok, props = so.propagate(assumptions=ass); so.delete()
    n = sum(1 for it in items if it[0] == 'GP')
    if goals is None: return (not ok), n
    return ok and all(lit(T) * s in props for T, s in goals), n
def run(R):
    c0 = R + 2; c1, c2, c3 = c0 + 1, c0 + 2, c0 + 3; q, p = R, R - 1; res = []
    for i in range(2, R - 3, 2):
        a, b = i, i + 2
        TS = [((0, b, c2, c3), -1), ((0, a, b, c2), +1), ((a, b, c1, c2), -1), ((a, b, c2, c3), +1)]
        okT, nT = block(R, [{0, a, a+1, b, b+1}], [i], [i+1], [], TS + [((b, b+1, c1, c2), +1)], range(a, b + 1))
        walks = []
        for x in range(b, R - 3, 2):
            okW, nW = block(R, [{0, x, x+1, x+2, x+3}, {0, b, x+1, x+2}, {0, b, x+2, x+3}], [], [],
                            [((x, x+1, c1, c2), +1), ((b, x+1, c1, c2), +1)], [((x+2, x+3, c1, c2), +1), ((b, x+3, c1, c2), +1)], range(x, x + 3))
            walks.append(okW)
        inv = [((p-1, p, c1, c2), +1), ((b, p, c1, c2), +1)]
        okB, nB = block(R, [{0, p-1, p, q}, {0, p, q, q+1}, {0, a, b, p}, {0, b, p, q}], [i, q], [p], TS + inv + [((0, b, q, c2), -1)], None, range(p-1, q + 1))
        okP, nP = block(R, [{0, a, b, q}], [i, q], [], TS[:2] + [((0, b, q, c2), +1)], None, [])
        res.append((i, okT, walks, okB, okP))
        print(f"R={R} {'B A mirror of ' if MIRROR[0] else 'A B '}end pair ({i},{q}): TOP={okT} ({nT} rel)  WALK x={list(range(b, R-3, 2))}: {walks}  BOTTOM={okB} ({nB} rel)  PLUS={okP} ({nP} rel)", flush=True)
    return res
if __name__ == "__main__":
    for a in sys.argv[1:]:
        if a == 'mirror': MIRROR[0] = True; continue
        run(int(a))
