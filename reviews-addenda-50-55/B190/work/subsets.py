import om
from itertools import combinations
from pysat.solvers import Solver
v, u, w, x, y, z, zp, a, b, c = range(10)
def test(n, facts, label):
    M = om.OM(n)
    for (e0, e1, L, ps) in facts:
        for p in ps:
            cc = M.circ([e0, e1] + list(L) + [p]); ref = cc[p]
            for e in [e0, e1]: M.cl += [[-ref, cc[e]], [ref, -cc[e]]]
            for e in L: M.cl += [[-ref, -cc[e]], [ref, cc[e]]]
    print(label, 'SAT' if M.solve()[0] else 'UNSAT')
allp = lambda ex: [p for p in range(10) if p not in ex]
test(10, [(v, u, [x, y, z], [w]), (v, w, [x, y, zp], [u]), (u, w, [a, b, c], [v])], 'only the three mutual facts (p=w,u,v), generic:')
test(10, [(v, u, [x, y, z], allp([v, u, x, y, z])), (v, w, [x, y, zp], allp([v, w, x, y, zp])), (u, w, [a, b, c], [v])], 'vu,vw full + uw only p=v:')
test(10, [(v, u, [x, y, z], allp([v, u, x, y, z])), (v, w, [x, y, zp], allp([v, w, x, y, zp])), (u, w, [a, b, c], [z, zp])], 'vu,vw full + uw only p=z,z\':')
test(10, [(v, u, [x, y, z], [w, zp]), (v, w, [x, y, zp], [u, z]), (u, w, [a, b, c], allp([u, w, a, b, c]))], 'vu,vw only inner (w,z\' / u,z) + uw full:')
test(10, [(v, u, [x, y, z], [a, b, c]), (v, w, [x, y, zp], [a, b, c]), (u, w, [a, b, c], [z, zp])], 'the 8 core facts only:')
test(10, [(v, u, [x, y, z], [w, a, b, c]), (v, w, [x, y, zp], [u, a, b, c]), (u, w, [a, b, c], [v])], 'p=w/u/v plus abc facts:')
