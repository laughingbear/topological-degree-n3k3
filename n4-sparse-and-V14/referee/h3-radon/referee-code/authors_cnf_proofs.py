# RUP certificates for the AUTHORS' own CNFs (rad.Enc exactly as radH.py builds them, mode full), solved with a
# different solver (Glucose 4.1 instead of CaDiCaL 1.5.3) and checked with the referee's checker.
# Usage: python3 authors_cnf_proofs.py <code dir> V h [max classes]
import sys, os, itertools, time, subprocess
sys.path.insert(0, sys.argv[1]); from rad import Enc
from pysat.solvers import Glucose4
V = int(sys.argv[2]); h = int(sys.argv[3]); mx = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
b = (V - 3) // 2; K = h * b - h * (h - 1) // 2 + 1; HERE = os.path.dirname(os.path.abspath(__file__)); PD = os.path.join(HERE, 'proofs'); os.makedirs(PD, exist_ok=True)
def canon(U): return min(tuple(sorted((s * (u - r)) % V for u in U)) for r in range(V) for s in (1, -1))
types = sorted({canon(U) for U in itertools.combinations(range(V), h) if 0 in U})
base = Enc(V)
for s in itertools.combinations(range(V), 6): base.gp(s)
nv = base.n; res = {'UNSAT, proof VERIFIED': 0, 'UNSAT, proof NOT verified': 0, 'SAT': 0}
for U in types[:mx]:
    E = Enc.__new__(Enc); E.__dict__.update(base.__dict__); E.cl = list(base.cl); E.n = nv; E.demand(U, K)
    t = time.time(); s = Glucose4(bootstrap_with=E.cl, with_proof=True); r = s.solve(); t = time.time() - t
    if r: res['SAT'] += 1; print(f'  U={U}: SAT', flush=True); s.delete(); continue
    cnf = os.path.join(PD, 'a.cnf'); pf = os.path.join(PD, 'a.drup')
    with open(cnf, 'w') as f:
        f.write(f'p cnf {E.n} {len(E.cl)}\n'); f.writelines(' '.join(map(str, c)) + ' 0\n' for c in E.cl)
    with open(pf, 'w') as f: f.write('\n'.join(s.get_proof()) + '\n')
    s.delete(); out = subprocess.run([os.path.join(HERE, 'rupcheck'), cnf, pf], capture_output=True, text=True).stdout
    ok = 's VERIFIED' in out; res['UNSAT, proof VERIFIED' if ok else 'UNSAT, proof NOT verified'] += 1
    print(f'  U={U}: UNSAT (Glucose4 {t:.1f} s), proof {"VERIFIED" if ok else "NOT VERIFIED " + out} ({os.path.getsize(pf)//1024} kB)', flush=True); os.remove(cnf); os.remove(pf)
print(f'authors\' CNF, V={V} h={h} K={K}, {min(mx, len(types))} of {len(types)} classes: {res}')
