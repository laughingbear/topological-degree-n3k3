# Control 1: true chirotopes of real shapes satisfy the model (all GP, neighbourly, deg3 for all real degree-3 edges)
import geo, comb, om, random
from pysat.solvers import Solver
random.seed(1)
lines = open('../data/neighborly10_4inscribed.txt').readlines()
ok = 0; rej = 0; trials = 0
for ln in random.sample(lines, 10):
    i, P = geo.parse_fraclist(ln); chi = geo.chirotope(P); F = geo.facets(chi, 10); r = comb.analyse(F, 10)
    M = om.OM(10)
    for (v, u), L in r['d3'].items(): M.deg3(v, u, sorted(L))
    assum = [M.var[S] if chi[S] > 0 else -M.var[S] for S in M.var]
    res, _ = M.solve(assumptions=assum)
    ok += res
    # Control 2: a false degree-3 claim (an edge of degree != 3 with a link-like triple taken from one of its facets) must be rejected
    for _ in range(2):
        e = random.choice([e for e, k in r['deg'].items() if k != 3])
        f = random.choice([f for f in F if set(e) <= set(f)])
        L = list(set(f) - set(e)) + [random.choice([p for p in range(10) if p not in f])]
        M2 = om.OM(10); M2.deg3(e[0], e[1], sorted(L))
        res2, _ = M2.solve(assumptions=assum); trials += 1; rej += (not res2)
print('true chirotopes accepted', ok, 'of 10; false claims rejected', rej, 'of', trials)
