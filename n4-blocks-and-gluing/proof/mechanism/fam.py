# fam.py -- P132 (2026-12-04, Fable 5.1): exact maximum of S for a shape under a relation family, totalizer descending from law + h + 2 (raised if SAT).
# Families: none (slot definitions only), Ronly, fullU, transfer (tp.build). Usage: python3 fam.py out.jsonl FAM V:U ...
import sys, json, time
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, fam = sys.argv[1], sys.argv[2]
for spec in sys.argv[3:]:
    Vs, Us = spec.split(':'); V = int(Vs); U = tuple(int(x) for x in Us.split(',')); h = len(U); b = (V-3)//2; law = h*b - h*(h-1)//2; t0 = time.time()
    if fam == 'none':
        E = tp.Enc(V, U)
        for (u, j) in E.terms(): E.slot(u, j)
    else: E = tp.build(V, U, fam)
    T = E.terms(); L = []
    for (u, j) in T: p, m = E.slot(u, j); L += [-p, m]
    tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
    def sat(K):
        k = len(T) - K
        return S.solve(assumptions=[-tot.rhs[k]]) if 0 <= k < len(L) else (k >= len(L))
    K = law + h + 2; raised = 0
    while K < h * (V - 4) and sat(K): K += h; raised += 1
    while not sat(K): K -= 1
    rec = dict(fam=fam, V=V, U=list(U), h=h, b=b, law=law, max=K, deficit=law-K, raised=raised, nclauses=len(E.cl), sec=round(time.time()-t0, 1))
    S.delete(); print(json.dumps(rec), flush=True); open(out, 'a').write(json.dumps(rec)+'\n')
