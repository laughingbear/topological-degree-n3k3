# sat_batch.py -- find exact maxima with my_sat.solve by scanning T upward (SAT at max, UNSAT at max+1).
import sys, time
from my_sat import solve
jobs = sys.argv[1] if __name__ == "__main__" else None
def maximum(n, m, mode, start):
    T = start
    while True:
        r, tb, ts, nv, ncl, nrel, _ = solve(n, m, T, mode)
        print(f'  n={n} m={m} {mode} gain>={T}: {"SAT" if r else "UNSAT"} [build {tb:.0f}s solve {ts:.0f}s vars {nv} clauses {ncl} rel {nrel}]', flush=True)
        if not r: return T - 1
        T += 1
if jobs == 'pent_win':
    res = {}
    for k in range(1, 9): res[k] = maximum(5, k, 'win', k + 1)   # expect SAT at k+1, UNSAT at k+2
    print('PENTAGON WINDOW MAXIMA k=1..8:', res, '; claimed k+1:', {k: k + 1 for k in res})
elif jobs == 'pent_cyc':
    res = {}
    for m in range(3, 10): res[m] = maximum(5, m, 'cyc', 2 * (m // 2))
    print('PENTAGON CLOSED m-GON MAXIMA m=3..9:', res, '; claimed (m=3..8): 2,4,4,6,6,8; bound m from P3(c)')
elif jobs == 'rung3_win':
    res = {}
    for k in range(1, 7): res[k] = maximum(8, k, 'win', 2 * k + 1)
    print('RUNG-3 (OCTAGON) WINDOW MAXIMA k=1..6:', res, '; expected 3,6,7,10,11,14; bound 2k+2 of P3(a):', {k: 2 * k + 2 for k in res})
