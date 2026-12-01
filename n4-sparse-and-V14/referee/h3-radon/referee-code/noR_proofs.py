# Referee's observation with certificates: triples at K = 3b - 1 are UNSAT with NO (R) and NO GP clauses at all
# (only: one sign per 4-subset + fan definitions + counting).  Glucose 4 + RUP proof checked by rupcheck.
import sys, os, subprocess, itertools
from myenc import MyEnc, solve
from my_results import classes
HERE = os.path.dirname(os.path.abspath(__file__)); PD = os.path.join(HERE, 'proofs'); os.makedirs(PD, exist_ok=True)
for V in (8, 10, 12, 14, 16):
    b = (V - 3) // 2; res = []
    for U in classes(V, 3):
        E = MyEnc(V); E.demand(U, 3 * b - 1); pf = os.path.join(PD, 'n.drup'); cnf = os.path.join(PD, 'n.cnf')
        r, _ = solve(E, 'g4', proof=pf)
        if r: res.append((U, 'SAT')); continue
        E.dimacs(cnf); out = subprocess.run([os.path.join(HERE, 'rupcheck'), cnf, pf], capture_output=True, text=True).stdout
        res.append((U, 'UNSAT+proof VERIFIED' if 's VERIFIED' in out else 'UNSAT, proof NOT verified'))
    import collections
    print(f'V={V} b={b}: triples, K = 3b-1 = {3*b-1}, no (R), no GP: {dict(collections.Counter(r for _, r in res))} over {len(res)} classes', flush=True)
