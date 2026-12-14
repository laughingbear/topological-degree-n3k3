"""t2a_validate.py (P442 T2a): validation of the joint encoder p442lib.Joint.
(a) counts of uniform rank-3 chirotopes with chi(012)=+ at N = 5, 6 (expected 384/2 = 192 and 23,808/2 = 11,904: P438 R0, batch 24).
(b) number of liftings with chi fixed at m = 6 on random real configurations: Joint vs own_om.Enc (model counts projected on the 15 sets).
(c) with chi fixed by units: max Phi, l_L, l_R from Joint (threshold descent) vs p439lib exact (RC2), on the chirotopes of a jsonl / json list.
usage: python3 t2a_validate.py VIOL69_JSON T1B_JSONL NSAMPLE"""
import sys, json, random, itertools
from p442lib import *
def count_models(cl, vs, cap=10 ** 6):
    n = 0
    with Solver(name='cadical153', bootstrap_with=cl) as s:
        while s.solve():
            m = set(l for l in s.get_model() if l > 0); n += 1
            s.add_clause([-v if v in m else v for v in vs])
            if n >= cap: break
    return n
for N, exp in ((5, 192), (6, 11904)):
    J = Joint(N, 0); c = count_models(J.cl, list(J.v3.values())); print('(a) N =', N, 'chirotopes with chi(012)=+ :', c, 'expected', exp, 'OK' if c == exp else 'MISMATCH')
rng = random.Random(4422); okb = 0
for trial in range(5):
    G = [tuple(rng.randint(-50, 50) for _ in range(3)) for _ in range(6)]
    try: chi = chi_from_G(G)
    except AssertionError: continue
    J = Joint(6, 1, chi=chi); a = count_models(J.cl, list(J.v4[0].values()))
    E = Enc(6, chi); b = count_models(E.cl, [v for S, v in E.v.items() if S[3] != 6])
    print('(b) liftings at m = 6:', a, b, 'OK' if a == b else 'MISMATCH'); okb += a == b
def jmax(N, chi, prs):
    for k in range(len(prs), -len(prs) - 1, -1):
        J = Joint(N, 1, chi=chi); J.ge(0, prs, k)
        r, m = J.solve()
        if r:
            lift = J.lift_of(m, 0); assert check_model(N, chi, lift) and val_sum(N, chi, lift, prs) >= k
            return k
items = [(9, v['m'], '69') for v in json.load(open(sys.argv[1]))]
rows = [json.loads(l) for l in open(sys.argv[2])]; rng.shuffle(rows)
items = items[:12] + [(r['N'], r['mask'], r['name']) for r in rows if r['N'] <= 9][:int(sys.argv[3])]
bad = 0
for N, mk, nm in items:
    chi = chi_from_mask(N, int(mk, 16)); q = quantities(N, chi)
    j = (jmax(N, chi, pairs(N)), jmax(N, chi, bandL(N)), jmax(N, chi, bandR(N)))
    ok = j == (q['phi'], q['lL'], q['lR']); bad += not ok
    print('(c)', nm, 'N', N, 'U', q['U'], 'p439lib (Phi,lL,lR) =', (q['phi'], q['lL'], q['lR']), 'Joint =', j, 'OK' if ok else 'MISMATCH', flush=True)
print('# (c) compared', len(items), 'mismatches', bad)
