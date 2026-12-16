# Every real configuration (random Gaussian vectors) must satisfy the referee's CNF with T = its own real gain.
import numpy as np, sys
sys.path.insert(0, '.')
from myenc import Enc
rng = np.random.default_rng(1)
def run(k, trials):
    ok = 0; gains = []
    for tr in range(trials):
        V = rng.standard_normal((8 + k, 4))
        chi = lambda t: int(np.sign(np.linalg.det(V[list(t)])))
        # real gain
        tot = 0
        for q in range(1, k + 1):
            J, K = 7 + q - 1, 7 + q
            for r in range(1, 6):
                G = (r, r+1, J, K); g = chi(G)
                if all(chi(G[:i] + (0,) + G[i+1:]) == -g for i in range(4)): tot += g
        gains.append(tot)
        e = Enc(k); e.build(tot)
        val = {}
        for S, v in e.X.items(): val[v] = chi(S) > 0
        # propagate the rest: unit-propagate by simple iteration over clauses using a SAT call with assumptions
        from pysat.solvers import Cadical153
        s = Cadical153(bootstrap_with=e.cl)
        r = s.solve(assumptions=[v if val[v] else -v for v in val])
        ok += r; s.delete()
    return ok, gains
for k, tr in ((3, 40), (6, 15)):
    ok, g = run(k, tr); print(f"k={k}: {ok}/{tr} real configs satisfy the CNF at T = own gain; gains seen {sorted(set(g))}")
