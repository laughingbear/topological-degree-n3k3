"""P422 encoding validation: number of models (chi(012) = +) at N = 5, 6, 7 vs 192, 11,904, 1,743,360.  usage: python v422.py"""
import sys; sys.path.insert(0, '.')
from b422 import Enc
from pysat.solvers import Solver
L = open('out/v422.log', 'w')
for N in (5, 6):
    E = Enc(N); s = Solver(name='cadical153', bootstrap_with=E.cl); c = 0
    while s.solve():
        M = s.get_model(); c += 1; s.add_clause([-v for v in M if abs(v) <= len(E.T)])
    print('N = %d: %d chirotopes with chi(012) = +' % (N, c), file=L, flush=True); print(N, c)
