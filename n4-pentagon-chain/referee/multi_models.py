# multi_models.py -- enumerate several distinct SAT sign maps for (n, m, T, mode) and try to realise each (realize.py logic, fewer restarts)
import sys, itertools, json, subprocess
from pysat.solvers import Cadical153
from my_sat import build
n, m, T, mode, nmod = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
cls, nv, var, sinkvars, nrel = build(n, m, T, mode)
s = Cadical153(bootstrap_with=cls)
for q in range(nmod):
    if not s.solve(): print('no more models'); break
    mset = set(x for x in s.get_model() if x > 0)
    model = {S: (1 if v in mset else -1) for S, v in var.items()}
    fn = f'model_{n}_{m}_{T}_{mode}_v{q}.json'; json.dump({' '.join(map(str, S)): v for S, v in model.items()}, open(fn, 'w'))
    s.add_clause([-v if v in mset else v for v in var.values()])       # block this chirotope
    out = subprocess.run(['timeout', '100', 'python3', 'realize.py', fn, str(n), str(m), mode, str(q + 7)], capture_output=True, text=True).stdout.strip().splitlines()
    print(f'model {q}:', out[-1] if out else '(timeout)', flush=True)
