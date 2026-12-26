# B384: the cycle condition straight from the definition (viewpoint z, three rays, p = z + lam (q - z), 0 < lam < 1), z3 nonlinear real arithmetic,
# compared with the answer of the linear program used in t1.py.   usage: python3 t1nl.py KIND N SEED RANGE
import sys, random, math, time, subprocess
from lib import *
from z3 import Solver, Real, Sum, Or, sat, unsat, unknown
kind, N, seed, R = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
src = open('/home/claude/blitz-D-2026-12-26/readers/B384/t1.py').read()
pre = src.split("t0 = time.time()")[0].split("kind, N, seed, R =")[1].split("\n", 1)[1]
exec(pre)   # rnd, rp, pol, gen from t1.py (my own file)
def nl_cycle(T, order):
    s = Solver(); s.set('timeout', 8000)
    z = [Real(f'z{c}') for c in range(3)]
    for t in T: s.add(z3_not_in_tri(z, t))
    for e in range(3):
        f, g = T[order[e]], T[order[(e+1) % 3]]
        a = [Real(f'a{e}_{k}') for k in range(3)]; b = [Real(f'b{e}_{k}') for k in range(3)]; lam = Real(f'lam{e}')
        s.add([x >= 0 for x in a + b]); s.add(Sum(a) == 1, Sum(b) == 1, lam > 0, lam < 1)
        for c in range(3):
            p = Sum([a[k]*f[k][c] for k in range(3)]); q = Sum([b[k]*g[k][c] for k in range(3)])
            s.add(p == z[c] + lam*(q - z[c]))
    return s.check()
def nl_cycle_inf(T, order):
    s = Solver(); s.set('timeout', 8000)
    v = [Real(f'v{c}') for c in range(3)]
    s.add(Or([x != 0 for x in v]))
    for e in range(3):
        f, g = T[order[e]], T[order[(e+1) % 3]]
        a = [Real(f'a{e}_{k}') for k in range(3)]; b = [Real(f'b{e}_{k}') for k in range(3)]; sc = Real(f's{e}')
        s.add([x >= 0 for x in a + b]); s.add(Sum(a) == 1, Sum(b) == 1, sc > 0)
        for c in range(3):
            p = Sum([a[k]*f[k][c] for k in range(3)]); q = Sum([b[k]*g[k][c] for k in range(3)])
            s.add(p == q + sc*v[c])
    return s.check()
n = agree = dis = unk = ncyc = 0; t0 = time.time()
while n < N:
    T = gen()
    if T is None: continue
    n += 1
    for o in ((0,1,2),(0,2,1)):
        lin_f = cycle(T, o, 'fin')[0]; lin_i = cycle(T, o, 'inf')[0]
        r1 = nl_cycle(T, o); r2 = nl_cycle_inf(T, o)
        for lin, r in ((lin_f, r1), (lin_i, r2)):
            if r == unknown: unk += 1
            elif (r == sat) == lin: agree += 1
            else: dis += 1; print('DISAGREE', T, o)
        ncyc += lin_f or lin_i
print(f'{kind} seed {seed} range {R}: triples {n}, queries {4*n}, agree {agree}, disagree {dis}, no answer in 8 s {unk}, queries with a cycle {ncyc}, seconds {time.time()-t0:.0f}', flush=True)
