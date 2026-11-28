"""Control of the M_0 counters (the link-bound clauses): with the chirotope of a real map fixed, 'M_0(v) = m' must be
SAT exactly for m = the exact M_0(v) of that map.  Shows the link-bound assumptions are not vacuous, although they
never changed an answer in the sweeps."""
import sys, json
sys.path.insert(0, '/home/claude/referee')
from lib import *
from sat import Enc
tot = 0; bad = 0; seen = {}
for name in ('sphere73_deg8_X4', 'sphere943_deg8_X4', 'sphere74_deg8_X3'):
    c = load('certificates/%s.json' % name); F = norm(c['facets']); o = orient(F); C = c['C']
    e = Enc(10, F); chi = e.chi_of_map(C); e.build()
    for v in range(10):
        M = Mk(F, o, C, v)
        for m in range(-6, 13):
            a = e.range_assumps(e.cnt0[v], m, m)
            r = e.s.solve(assumptions=a + chi) if a is not None else False
            tot += 1; bad += (r != (m == M[0]))
        seen.setdefault(name, []).append((v, M[0], 8 - M[0]))
    e.close()
print('queries', tot, 'wrong', bad); print(seen)
json.dump({'queries': tot, 'wrong': bad, '(v, M_0, w_v)': seen}, open('/home/claude/referee/out_C_controls3.json', 'w'), indent=1)
