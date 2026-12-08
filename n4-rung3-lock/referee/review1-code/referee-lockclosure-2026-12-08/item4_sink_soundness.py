# Item 4 (empirical part): the one-directional sink encoding is exact for ">= g" objectives.
# For one cell G = {i,i+1,c,c+1} (5 chirotope signs involved) and for g in {-1, 0, 1}:
#   { chi : exists p, n with (sink clauses) and p - n >= g }  ==  { chi : actual signed sink value >= g }, exhaustively (2^5).
# Then for a whole column (6 cells, 25 chi signs): random sample of 20000 chi assignments, same equality with the totalizer
# (own encoder) and the seqcounter (package encoder).
import sys, itertools, random
sys.path.insert(0, '/home/claude/review/my'); sys.path.insert(0, '/home/claude/review/zip/lock-closure-review')
from ref_f6 import *
from pysat.solvers import Cadical153
import p287g_closure_lib as PK

V = 16; ch = Chirotope(V); eps = moment_eps(V)

def actual_gain(chi_val, cells):
    """chi_val: dict sorted-4-set -> +-1 ; signed sinks over the cells (rows at vertex 0)."""
    def chi(t):
        return sort_sign(t) * chi_val[tuple(sorted(t))]
    g = 0
    for G in cells:
        if all(chi(G[:k] + (0,) + G[k + 1:]) * chi(G) < 0 for k in range(4)):
            g += eps[G] * chi(G)
    return g

# (a) one cell, exhaustive
c = 9
for i in (1, 6):
    G = (i, i + 1, c, c + 1)
    sets = sorted({G} | {tuple(sorted(G[:k] + (0,) + G[k + 1:])) for k in range(4)})
    bad = 0
    for g in (-1, 0, 1):
        col = Column(ch, c, None, ch.nvar, eps)       # sink defs for all 6 cells, no gain
        p, n = col.p[i - 1], col.n[i - 1]
        from pysat.card import CardEnc, EncType
        enc = CardEnc.atleast(lits=[p, -n], bound=g + 1, top_id=col.top, encoding=EncType.totalizer)
        cl = col.cl + enc.clauses
        for signs in itertools.product((1, -1), repeat=len(sets)):
            cv = dict(zip(sets, signs))
            assume = [s * ch.var[S] for S, s in cv.items()]
            with Cadical153(bootstrap_with=cl) as so:
                sat = so.solve(assumptions=assume)
            bad += sat != (actual_gain(cv, [G]) >= g)
    print(f"cell {G}: encoded 'p - n >= g' vs actual sink >= g, g in -1..1, all 32 sign patterns: mismatches {bad}")

# (b) whole column, random
cells = [(i, i + 1, c, c + 1) for i in range(1, 7)]
sets = sorted({S for G in cells for S in [G] + [tuple(sorted(G[:k] + (0,) + G[k + 1:])) for k in range(4)]})
print(f"column {c}: {len(sets)} chirotope signs in the sink definitions")
random.seed(4)
bad_own = bad_pkg = 0; N = 4000
for g in (0, 1, 2, 3):
    col = Column(ch, c, g, ch.nvar, eps); cl_own = [cl_ for cl_ in col.cl if True]
    # own encoder without relations: rebuild with shapes=() so only sinks + gain remain
    col2 = Column(ch, c, g, ch.nvar, eps, shapes=()); cl_own = col2.cl
    # package encoder: sink_vars + seqcounter, no relations
    import p230_single_vertex as P
    from pysat.card import CardEnc, EncType
    cl_pkg = []; lits, top = P.sink_vars([(i, c) for i in range(1, 7)], PK.chi, PK.eps, PK.NV + 10, cl_pkg)
    enc = CardEnc.atleast(lits=lits, bound=g + 6, top_id=top, encoding=EncType.seqcounter); cl_pkg += enc.clauses
    so1 = Cadical153(bootstrap_with=cl_own); so2 = Cadical153(bootstrap_with=cl_pkg)
    for _ in range(N):
        cv = {S: random.choice((1, -1)) for S in sets}
        want = actual_gain(cv, cells) >= g
        bad_own += so1.solve(assumptions=[s * ch.var[S] for S, s in cv.items()]) != want
        bad_pkg += so2.solve(assumptions=[s * PK.var[S] for S, s in cv.items()]) != want
    so1.delete(); so2.delete()
print(f"column, g = 0..3, {N} random sign patterns each: mismatches own(totalizer) {bad_own}, package(seqcounter) {bad_pkg}")
