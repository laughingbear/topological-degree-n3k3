# In the OM model: does "degree 3 with link xyz" defined by facets (vuxy, vuyz, vuxz facets, no other facet at vu)
# imply the shadow facts?  n named elements, v=0,u=1,x=2,y=3,z=4.
import om
from itertools import combinations
import sys
for n in [int(a) for a in sys.argv[1:]] or (7, 8, 9):
    M = om.OM(n); v, u, x, y, z = range(5)
    def facet_lits(T):
        rest = [r for r in range(n) if r not in T]
        return [M.lit(list(T) + [r]) for r in rest]
    for T in [(v, u, x, y), (v, u, y, z), (v, u, x, z)]:
        L = facet_lits(T)
        # constant: all equal
        for l in L[1:]: M.cl += [[-L[0], l], [L[0], -l]]
    for p, q in combinations([r for r in range(n) if r not in (v, u)], 2):
        if {p, q} in ({x, y}, {y, z}, {x, z}): continue
        L = facet_lits((v, u, p, q)); M.cl.append(L); M.cl.append([-l for l in L])  # not constant
    allok = True
    for p in range(5, n):
        c = M.circ([v, u, x, y, z, p]); ref = c[p]
        # negation of shadow fact: some element disagrees
        aux = []
        for e, want in [(v, 1), (u, 1), (x, -1), (y, -1), (z, -1)]:
            aux.append((c[e], want))
        # build: NOT( all agree ) ; agree_e <-> (c[e] == ref) if want 1 else (c[e] != ref)
        top = M.nv + 1000 + p*10; extra = []
        sel = []
        for k, (l, want) in enumerate(aux):
            s = top + k; sel.append(s)
            # s -> disagreement for element k
            if want == 1: extra += [[-s, l, ref], [-s, -l, -ref]]
            else: extra += [[-s, l, -ref], [-s, -l, ref]]
        extra.append(sel)
        from pysat.solvers import Solver
        with Solver(name='cadical153', bootstrap_with=M.cl + extra) as s:
            r = s.solve()
        print('n', n, 'p', p, 'shadow fact can fail:' , r); allok &= (not r)
    print('n', n, 'facet definition implies all shadow facts:', allok)
