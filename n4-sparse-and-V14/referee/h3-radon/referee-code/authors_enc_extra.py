# cross-check of two of the referee's extra findings with the AUTHORS' encoder (rad.py)
import sys, itertools
sys.path.insert(0, sys.argv[1]); import rad
for V, dist in ((12, 4), (12, 6), (14, 6)):
    U = (0, dist); K = 2 * ((V - 3) // 2); S = sorted({(u + k) % V for u in U for k in range(-2, 3)})
    print(f'rad.py: V={V} distance={dist} K=2b: (R) only {rad.run(V, U, K)[0]}; + GP on the 6-sets inside pair+-2 ({len(S)} pts): {rad.run(V, U, K, list(itertools.combinations(S, 6)))[0]}; + all GP: {rad.run(V, U, K, list(itertools.combinations(range(V), 6)))[0]}', flush=True)
# the (R) clauses removed from rad.py's encoding (they are the first 2*C(V,5) clauses of Enc)
from math import comb
def run_noR(V, U, K):
    E = rad.Enc(V); E.cl = E.cl[2 * comb(V, 5):]; E.demand(U, K); return 'SAT' if E.solve() else 'UNSAT'
for V in (8, 10):
    b = (V - 3) // 2
    print(f'rad.py with the (R) clauses deleted, V={V}: pairs K=2b by distance:', {d: run_noR(V, (0, d), 2 * b) for d in range(1, V // 2 + 1)}, flush=True)
    types = sorted({tuple(sorted((y, z - y, V - z))): (0, y, z) for y in range(1, V) for z in range(y + 1, V)}.items())
    print(f'rad.py with the (R) clauses deleted, V={V}: triples K=3b-1:', {g: run_noR(V, U, 3 * b - 1) for g, U in types}, flush=True)
