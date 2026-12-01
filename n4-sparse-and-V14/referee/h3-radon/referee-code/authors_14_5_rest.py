# The classes at (V, h) = (14, 5) that the authors did NOT run, with the AUTHORS' encoder (rad.Enc, all GP, mode "lean"
# exactly as radH.py: all 120 orderings, sides all + or all -), K = f + 1 = 16.  Usage: python3 authors_14_5_rest.py <code dir> [first] [last]
import sys, itertools, time
sys.path.insert(0, sys.argv[1])
from rad import Enc
V, h = 14, 5; b = 5; K = h * b - h * (h - 1) // 2 + 1
def canon(U): return min(tuple(sorted((s * (u - r)) % V for u in U)) for r in range(V) for s in (1, -1))
types = sorted({canon(U) for U in itertools.combinations(range(V), h) if 0 in U}); assert len(types) == 79
first = int(sys.argv[2]) if len(sys.argv) > 2 else 19; last = int(sys.argv[3]) if len(sys.argv) > 3 else 79
base = Enc(V)
for s in itertools.combinations(range(V), 6): base.gp(s)
nv = base.n
for i in range(first, last):
    U = types[i]; E = Enc.__new__(Enc); E.__dict__.update(base.__dict__); E.cl = list(base.cl); E.n = nv
    E.demand(U, K, mixed=False, maxord=120); t = time.time(); r = 'SAT' if E.solve() else 'UNSAT'
    print(f'  class {i} U={U}: {r} ({time.time()-t:.1f} s)', flush=True)
