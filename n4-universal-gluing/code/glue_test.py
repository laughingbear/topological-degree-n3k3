# glue_test.py -- P143a: Universal Gluing check. U ordered piece by piece; for the piece B (a contiguous part of the ordering),
# max over chi in T(U) of B's twisted slot sum (twist N_u = all points before u in the ordering) must be <= max over G(B) of S_B (B alone, (R) dropped).
# Usage: python3 glue_test.py V "0,1,2|3,4,5"   (pieces separated by |)
import sys, json, itertools
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
def maxsum(V, order, fans, nor):
    tp.DROP = set(range(100000)) if nor else set()
    E = tp.build(V, order, 'transfer'); L = []; n = 0
    for (u, j) in E.terms():
        if u in fans: p, m = E.slot(u, j); L += [-p, m]; n += 1
    tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
    K = n
    while not S.solve(assumptions=[-tot.rhs[n - K]]): K -= 1
    S.delete(); tp.DROP = set(); return K
V = int(sys.argv[1]); pieces = [tuple(int(x) % V for x in p.split(',')) for p in sys.argv[2].split('|')]
order = tuple(x for p in pieces for x in p)
res = {'V': V, 'pieces': pieces, 'max_T_U': maxsum(V, order, set(order), False), 'pieces_detail': []}
for B in pieces:
    tw = maxsum(V, order, set(B), False); g = maxsum(V, B, set(B), True)
    res['pieces_detail'].append({'B': B, 'max_twisted_in_T(U)': tw, 'max_G(B)': g, 'ok': tw <= g})
res['gluing_bound'] = sum(d['max_G(B)'] for d in res['pieces_detail']); res['ok'] = all(d['ok'] for d in res['pieces_detail']) and res['max_T_U'] <= res['gluing_bound']
print(json.dumps(res), flush=True)
