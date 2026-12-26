import om, time
from itertools import combinations
v, u, w, x, y, z, zp = range(7)
base = [x, y, z, zp]; names = {x: 'x', y: 'y', z: 'z', zp: "z'"}
results = []
for k in range(0, 4):
    for S in combinations(base, k):
        n = 7 + (3 - k)
        t = list(S) + list(range(7, n))
        for solver in ('cadical153', 'glucose4', 'minisat22'):
            M = om.OM(n)
            M.deg3(v, u, [x, y, z]); M.deg3(v, w, [x, y, zp]); M.deg3(u, w, t)
            t0 = time.time(); r, _ = M.solve(solver)
            results.append((''.join(names[s] for s in S) or '-', n, solver, r, round(time.time()-t0, 2)))
            print(results[-1], flush=True)
# controls: without uw (must be SAT, any n from 7 to 10)
for n in (7, 8, 9, 10):
    M = om.OM(n); M.deg3(v, u, [x, y, z]); M.deg3(v, w, [x, y, zp]); print('control no uw n', n, M.solve()[0])
# same-link case with one more corner: vu|xyz, vw|xyz, n = 7  (6 named + 1)
M = om.OM(7); M.deg3(0, 1, [3, 4, 5]); M.deg3(0, 2, [3, 4, 5]); print('same link, 7 corners:', M.solve()[0])
M = om.OM(6); M.deg3(0, 1, [3, 4, 5]); M.deg3(0, 2, [3, 4, 5]); print('same link, 6 corners:', M.solve()[0])
