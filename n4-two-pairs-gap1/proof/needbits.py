# needbits.py -- P117 (2026-12-04, Opus 5.5). Which position bits must neighbouring steps share for the chain to see the arc bound?
# Build the arc of the transfer instance as SEPARATE step models (one per arc edge, as in the chain: F + the edge's free endpoints, all kept
# relations inside, the slots of that edge). Brackets of F are shared by all models. For a free point p between two edges and a triple t of F,
# the two models' copies of chi(t + p) are made equal only under a selector s_t (one selector per triple, for all points).
# With all selectors on this is the transfer relaxation of the arc; with all off it is the chain with no bits. Ask "ARC >= target + 1" under
# all selectors and read the core: the triples whose sharing is needed. Usage: python3 -I needbits.py out.json V target [fixmin]
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chaingen as G
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, V, target = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); fixmin = int(sys.argv[4]) if len(sys.argv) > 4 else None
sh = G.Shape(V, (0, 1, 3, 4)); F = set(sh.F)
models = []; top = 0; cl = []
def shift(c, off): return [l + off if l > 0 else l - off for l in c]
for e in sh.arc_edges:
    pts = tuple(x for x in (e % V, (e + 1) % V) if x not in F)
    M = G.Model(sh, pts, [e]); off = top
    cl += [shift(c, off) for c in M.E.cl]; models.append((M, off, pts)); top += M.E.nv + 1
# share the brackets of F
def gv(M, off, S): return M.E.var(list(S)) + off
for f in sh.FOURS:
    vs = [gv(M, off, f) for M, off, _ in models]
    for a, b in zip(vs, vs[1:]): cl += [[-a, b], [a, -b]]
sel = {}
for t in sh.TRIPLES:
    top += 1; sel[t] = top
for (M1, o1, p1), (M2, o2, p2) in zip(models, models[1:]):
    shared = set(p1) & set(p2); assert len(shared) == 1; p = shared.pop()
    for t in sh.TRIPLES:
        a, b = gv(M1, o1, list(t) + [p]), gv(M2, o2, list(t) + [p]); s = sel[t]
        cl += [[-s, -a, b], [-s, a, -b]]
lits = []
for M, off, _ in models:
    for (p, m) in M.slots: lits += [-(p + off), m + off]
ns = len(lits) // 2; tot = ITotalizer(lits=lits, ubound=len(lits), top_id=top); cl += tot.cnf.clauses
k = len(lits) - (target + 1 + ns); assume = [-tot.rhs[k]]
R = {'V': V, 'm': len(sh.arc), 'target': target, 'nslots': ns}
S = Solver(name='cadical195', bootstrap_with=cl)
R['all_shared_ARC_ge_target+1'] = S.solve(assumptions=assume + list(sel.values()))
core0 = set(S.get_core() or []) if not R['all_shared_ARC_ge_target+1'] else set()   # read the core BEFORE any other solve call
R['none_shared_ARC_ge_target+1'] = S.solve(assumptions=assume)
if not R['all_shared_ARC_ge_target+1']:
    core = [t for t, s in sel.items() if s in core0]
    # shrink the core: drop a triple if still UNSAT without it
    cur = list(core)
    for t in list(core):
        trial = [x for x in cur if x != t]
        if not S.solve(assumptions=assume + [sel[x] for x in trial]): cur = trial
    R['core'] = [list(t) for t in core]; R['minimal'] = [list(t) for t in cur]
json.dump(R, open(out, 'w'), indent=1); print(json.dumps(R))
