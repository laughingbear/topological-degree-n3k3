# B384: are the clauses "points in the planes of the triangles included" and "points at infinity included" needed?
# Search for triples without common heights for which NO finite viewpoint off all three planes sees a cycle.
# usage: python3 t1deg.py KIND N SEED RANGE
import sys, random, math, time
from lib import *
from z3 import Solver, Real, Sum, Or, sat
kind, N, seed, R = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
src = open('/home/claude/blitz-D-2026-12-26/readers/B384/t1.py').read()
exec(src.split("t0 = time.time()")[0].split("kind, N, seed, R =")[1].split("\n", 1)[1])
def generic_cycle(T, order):
    s = Solver(); z = [Real(f'z{c}') for c in range(3)]
    for t in T:
        n = cross(sub(t[1], t[0]), sub(t[2], t[0]))
        e = sum(n[c]*(z[c] - t[0][c]) for c in range(3)); s.add(Or(e > 0, e < 0))
    for e in range(3):
        f, g = T[order[e]], T[order[(e+1) % 3]]
        a = [Real(f'a{e}_{k}') for k in range(3)]; b = [Real(f'b{e}_{k}') for k in range(3)]
        s.add([x >= 0 for x in a + b]); s.add(Sum(a) - Sum(b) == 1, Sum(b) > 0)
        for c in range(3): s.add(Sum([a[k]*f[k][c] for k in range(3)]) - Sum([b[k]*g[k][c] for k in range(3)]) == z[c])
    return s.check() == sat
n = ncyc = nogeneric = inf_only = bad = 0; ex = []
while n < N:
    T = gen()
    if T is None: continue
    n += 1
    H = heights(T)[0]; C, cc = any_cycle3(T)
    if H == C: bad += 1; print('THEOREM 1 FAILS', T)
    if C:
        ncyc += 1
        if not any(generic_cycle(T, o) for o in ((0,1,2),(0,2,1))):
            nogeneric += 1
            fin = any(cycle(T, o, 'fin')[0] for o in ((0,1,2),(0,2,1)))
            if not fin: inf_only += 1
            if len(ex) < 2: ex.append((T, cc, 'finite viewpoint exists' if fin else 'only viewpoints at infinity'))
print(f'{kind} seed {seed} range {R}: triples {n}, heights xor cycle failed {bad}, with cycle {ncyc}, of these: no finite viewpoint off the three planes {nogeneric}, only viewpoints at infinity {inf_only}')
for e in ex: print('   example', e)
