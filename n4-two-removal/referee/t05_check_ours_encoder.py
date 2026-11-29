"""Rule 4 (code reading, backed by instrumentation): the authors' ours/t2enc.py and ours/views.py.
(a) variable numbering: every cardinality call gets top >= pool.top, returns top_out >= top_in, and its clauses use only
    its own input literals plus auxiliaries in (top_in, top_out]  -> no collisions;
(b) their floating-point eps equals the referee's exact eps for every facet of every polytope used;
(c) semantics on real maps: with chi fixed to a real integer map, their formulas are SAT exactly when they should be."""
import sys, json, glob, random
OURS = sys.argv[1]; DATA = sys.argv[2]
sys.path.insert(0, '/home/claude/referee'); sys.path.insert(1, OURS)
import numpy as np
from itertools import combinations
import t2enc
from pysat.solvers import Cadical153
from ref_core import *

calls = []
orig = t2enc.Enc.atleast
def wrapped(s, plus, minus, K, top):
    c, t2 = orig(s, plus, minus, K, top)
    calls.append((s, list(plus), list(minus), K, top, t2, c))
    return c, t2
t2enc.Enc.atleast = wrapped

def check_numbering(V, d, b, mode):
    calls.clear()
    E, cls = t2enc.build(V, d, b, mode)
    pt = E.pool.top
    prev = pt
    ntriv = 0
    for (s, plus, minus, K, top, t2, c) in calls:
        assert top >= pt and top == prev, ("top not threaded", top, prev, pt)
        assert t2 >= top, ("top decreased", top, t2)
        inp = {abs(l) for l in plus} | {abs(l) for l in minus}
        assert max(inp) <= pt
        for clause in c:
            for l in clause:
                assert abs(l) in inp or top < abs(l) <= t2, ("foreign variable", l, top, t2)
        if not c or c == [[]]:
            ntriv += 1
        prev = t2
    assert max(abs(l) for cl in E.cl for l in cl) <= pt
    return len(calls), ntriv

tot = 0
for V in (7, 8, 9, 10):
    b = (V - 3) // 2
    for mode in ('none', 'adj', 'all', 'single', 'one', 'win2', 'gap2'):
        for d in range(-2, 9):
            for sh in (0, -1):
                n, nt = check_numbering(V, d, b + sh, mode); tot += n
print("(a) numbering: %d cardinality calls checked, no collision, top always threaded and non-decreasing" % tot)

# (b) eps
bad = 0; cnt = 0
for V in range(7, 15):
    E = t2enc.Enc.__new__(t2enc.Enc)
    t = np.arange(1, V + 1) / V; P = np.stack([t, t**2, t**3, t**4], 1)
    sets = [()] + [(j,) for j in range(V)] + list(combinations(range(V), 2))
    for S in sets:
        lab = [x for x in range(V) if x not in S]
        tab = eps_table(V, tuple(lab))
        F = t2enc.cyc_facets(lab)
        assert sorted(F) == sorted(tab)
        cen = P[lab].mean(0)
        for G in F:
            e = int(np.sign(np.linalg.det(P[list(G)] - cen))); cnt += 1
            bad += (e != tab[G])
print("(b) eps: %d facet orientations (V=7..14, zero/one/two vertices removed) compared with exact rationals, mismatches: %d" % (cnt, bad))

# (c) semantics on real maps
rng = random.Random(11)
maps = [[tuple(int(x) for x in v) for v in json.load(open(f))] for f in sorted(glob.glob(DATA + '/map_*.json'))]
maps += [rand_map(V, 30, rng) for V in (7, 8, 9, 10) for _ in range(3)]
nq = 0
def sat(E, cls, ass):
    if any(len(c) == 0 for c in cls): return False
    S = Cadical153(bootstrap_with=E.cl + cls); r = S.solve(assumptions=ass); S.delete(); return r
for C in maps:
    V = len(C); d = deg(C)
    def assum(E): return [E.var[S] if det4(*(C[i] for i in S)) > 0 else -E.var[S] for S in combinations(range(V), 4)]
    for dd in (d - 1, d, d + 1):
        E, cls = t2enc.build(V, dd, 0, 'none'); assert sat(E, cls, assum(E)) == (dd == d); nq += 1
    a0 = d - deg(C, V, (0, 1)); c0 = d - deg(C, V, (0,))
    for mode, cost in (('one', a0), ('single', c0)):
        for bb in (cost - 2, cost - 1, cost, cost + 1):          # their test asks cost >= bb+1
            E, cls = t2enc.build(V, d, bb, mode); assert sat(E, cls, assum(E)) == (cost >= bb + 1), (mode, cost, bb); nq += 1
    if V <= 10:
        _, cc, aa = costs(C)
        pc = pair_costs(C)
        for mode, mn in (('adj', min(aa)), ('all', min(pc.values()))):
            for bb in (mn - 1, mn):
                E, cls = t2enc.build(V, d, bb, mode); assert sat(E, cls, assum(E)) == (mn >= bb + 1); nq += 1
print("(c) semantics: %d queries on %d real maps with chi fixed: their encoder agrees with the exact degrees/costs" % (nq, len(maps)))
