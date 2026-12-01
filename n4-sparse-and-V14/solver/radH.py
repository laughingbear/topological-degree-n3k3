# The depth law (H) in the Radon relaxation with all Grassmann-Pluecker relations: for every class of h-sets U
# (up to rotation and reflection of the cycle), is "sum >= f_b(h) + 1" unsatisfiable?   Usage: python3 radH.py V h seconds [full|lean]
# As cold-reviewed on 2026-11-30, plus the count of classes not run after a time-out (the referee's correction 7).
import itertools, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rad import Enc
if __name__ != "__main__": raise ImportError
V = int(sys.argv[1]); h = int(sys.argv[2]); tl = float(sys.argv[3]); b = (V - 3) // 2; K = h * b - h * (h - 1) // 2 + 1; t0 = time.time()
mode = sys.argv[4] if len(sys.argv) > 4 else 'full'
kw = dict(full=dict(), lean=dict(mixed=False, maxord=120), tiny=dict(mixed=False, maxord=24))[mode]
def canon(U):
    best = None
    for r in range(V):
        for sgn in (1, -1):
            W = tuple(sorted((sgn * (u - r)) % V for u in U))
            if best is None or W < best: best = W
    return best
types = sorted({canon(U) for U in itertools.combinations(range(V), h) if 0 in U})
six = list(itertools.combinations(range(V), 6)); res = {'UNSAT': 0, 'SAT': 0}; sat = []
base = Enc(V)
for s in six: base.gp(s)
ncl = len(base.cl); nv = base.n
for U in types:
    E = Enc.__new__(Enc); E.__dict__.update(base.__dict__); E.cl = list(base.cl); E.n = nv
    E.demand(U, K, **kw); t = time.time(); r = 'SAT' if E.solve() else 'UNSAT'; res[r] += 1
    if r == 'SAT': sat.append(U)
    print(f'  U={U}: {r} ({time.time()-t:.1f} s)', flush=True)
    if time.time() - t0 > tl: print('  time limit reached'); break
notrun = len(types) - res['UNSAT'] - res['SAT']
print(f'V={V} b={b} h={h}: bound f={K-1}; "sum >= {K}" over {len(types)} types of U (up to rotation and reflection): {res}; not run: {notrun}; SAT types: {sat}; total {time.time()-t0:.0f} s', flush=True)
