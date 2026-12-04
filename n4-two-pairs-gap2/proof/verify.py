# verify.py -- P113 (2026-12-04, Opus 5.5). Independent checks of the gap-2 cover (p112b): 
# (1) every kept case again with tables built at another label set Vt and solver (default glucose4), from length 3, all odd lengths;
#     and coverage of "FIX >= 3" re-checked on a fresh 8-point model at Vt; Lemma F and Lemma U again at Vt.
# (2) every kept case on REAL transfer instances (no chain): cube + FIX >= 3  =>  exact max ARC <= 2m - 1 at V = 11, 13, 15, 17;
#     control: models attaining the case's bound exist (record how often), and the claim "ARC <= 2m - 2" must fail for some case and length.
# Usage: python3 -I verify.py cover.json out.json Vt solver
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chain4 as C, tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
cov = json.load(open(sys.argv[1])); out = sys.argv[2]; Vt = int(sys.argv[3]); sol = sys.argv[4]; z = 4; t0 = time.time(); R = {}
cases = [([(tuple(f), s) for f, s in c['cube']], [tuple(t) for t in c['bits']]) for c in cov['cases']]
# (1)
M = C.Model(Vt, z, (), C.FIX_EDGES(Vt, z), sol); R['F_max'] = M.maxweight([]); M.close()
T = C.arc_tables(Vt, z, 2, C.ROWS4, solver=sol); R['U'] = C.all_lengths(T, 'odd', 0, n0=3)['ok']
ok1 = []
for cube, bits in cases:
    T = C.arc_tables(Vt, z, 2, bits, cube=cube, solver=sol, fixmin=3); r = C.all_lengths(T, 'odd', 1, n0=3); ok1.append([r['ok'], r.get('k0')])
R['chain_cases_ok'] = sum(o for o, _ in ok1); R['chain_cases'] = len(ok1); R['k0'] = sorted(set(k for _, k in ok1 if k is not None))
M = C.Model(Vt, z, (), C.FIX_EDGES(Vt, z), sol)
for cube, _ in cases: M.S.add_clause([-l for l in M.cube(cube)])
R['covered'] = not M.S.solve(assumptions=M.atleast(3)); M.close()
print('part 1', json.dumps(R), round(time.time()-t0, 1), flush=True)
# (2)
direct = []; attained = 0; minus2_fail = 0
for Vr in (11, 13, 15, 17):
    L = C.lab(Vr, z); E = tp.build(Vr, (0, 1, 4, 5), 'transfer'); T_ = E.terms(); fe = set(C.FIX_EDGES(Vr, z))
    F = [E.slot(u, j) for (u, j) in T_ if j in fe]; A = [E.slot(u, j) for (u, j) in T_ if j not in fe]
    fn = [l for p, m in F for l in (-p, m)]; an = [l for p, m in A for l in (-p, m)]
    ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); at = ITotalizer(lits=an, ubound=len(an), top_id=ft.top_id)
    S = Solver(name=sol, bootstrap_with=E.cl + ft.cnf.clauses + at.cnf.clauses); m = Vr - 8
    f3 = [-ft.rhs[len(fn) - (3 + len(F))]]
    def ge(K): return [-at.rhs[len(an) - (K + len(A))]]
    for i, (cube, _) in enumerate(cases):
        cl = [E.var([L[a] for a in f]) * s for f, s in cube]
        if not S.solve(assumptions=f3 + cl): direct.append([Vr, i, 'infeasible']); continue
        viol = S.solve(assumptions=f3 + cl + ge(2 * m))          # must be UNSAT
        att = S.solve(assumptions=f3 + cl + ge(2 * m - 1))       # case's bound attained?
        direct.append([Vr, i, 'VIOLATION' if viol else 'ok', att]); attained += att
        if att: minus2_fail += 1                                  # attaining 2m-1 refutes the stronger claim 2m-2
    S.delete()
R['direct'] = {'checks': len(direct), 'violations': sum(1 for d in direct if d[2] == 'VIOLATION'), 'infeasible': sum(1 for d in direct if d[2] == 'infeasible'),
               'attained': attained, 'control_stronger_claim_refuted': minus2_fail}
R['sec'] = round(time.time()-t0, 1); R['Vt'] = Vt; R['solver'] = sol
json.dump({'summary': R, 'chain_per_case': ok1, 'direct': direct}, open(out, 'w'), indent=0); print('part 2', json.dumps(R['direct']), flush=True)
