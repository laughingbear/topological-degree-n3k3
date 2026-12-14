"""t1c_block.py (P442 T1c): the corner block at the lifting level.  Labels 0..5 stand for 0,1,2,n-2,n-1,n (only the order type enters).
JOINT: chirotope free on 6 labels + inf, the four dominoes 0134 0145 1234 1245 (pairs (1,4) (1,5) (2,4) (2,5)) crossing and lifted +.
UNSAT <=> whenever the four corner pairs all cross, no lifting has all four at + (so their sum is <= 2).  Also the count of chirotopes
with the four crossing (chi(012)=+), each checked non-liftable-all-plus by brute force over all 2^15 sign vectors of the lifted 4-sets."""
import sys, itertools
from p442lib import *
N = 6; P = [(1, 4), (1, 5), (2, 4), (2, 5)]
res = {}
for nm in ('cadical153', 'glucose4', 'minisat22'):
    J = Joint(N, 1)
    for p in P: J.cl.append([J.cross(*p)]); J.cl.append([J.v4[0][dom(*p)]])
    res[nm] = J.solve(nm)[0]
print('JOINT corner block all + :', res)
# control: the same with one pair dropped must be SAT
for drop in P:
    J = Joint(N, 1)
    for p in P:
        J.cl.append([J.cross(*p)])
        if p != drop: J.cl.append([J.v4[0][dom(*p)]])
    r, m = J.solve()
    ok = r and check_model(N, J.chi_of(m), J.lift_of(m, 0))
    print('  all four cross, + on all but', drop, ':', r, 'model passes direct GP check:', ok)
# brute force: enumerate chirotopes with the four crossing, then all liftings by direct GP check on 2^15 patterns
J = Joint(N, 0)
for p in P: J.cl.append([J.cross(*p)])
chis = []
with Solver(name='cadical153', bootstrap_with=J.cl) as s:
    vs = list(J.v3.values())
    while s.solve():
        m = set(l for l in s.get_model() if l > 0); chis.append({t: (1 if v in m else -1) for t, v in J.v3.items()})
        s.add_clause([-v if v in m else v for v in vs])
print('chirotopes (chi(012)=+) with the four corner pairs crossing:', len(chis))
S4 = list(itertools.combinations(range(N), 4)); D = [dom(*p) for p in P]; mx = []
for chi in chis[:int(sys.argv[1]) if len(sys.argv) > 1 else len(chis)]:
    best = -9
    rest = [S for S in S4 if S not in D]
    for dv in itertools.product((1, -1), repeat=4):
        if sum(dv) <= best: continue
        found = False
        for rv in itertools.product((1, -1), repeat=len(rest)):
            val = dict(zip(D, dv)); val.update(zip(rest, rv))
            for t, sg in chi.items(): val[t + (N,)] = sg
            if gp_check_full(N, val): found = True; break
        if found: best = sum(dv)
    mx.append(best)
from collections import Counter
print('brute-force max of the corner sum over all liftings, by chirotope:', sorted(Counter(mx).items()))
