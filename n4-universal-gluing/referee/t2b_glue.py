# t2b_glue.py -- same test as t2_glue.py, for the heavier shapes: the piece maxima are exact; for U itself the refutation test is one UNSAT call
# ("S_U >= UG bound + 1" over T(U)), and the exact max_T(U) is computed only within a time cap (otherwise a lower bound is reported).
# Usage: python3 -I t2b_glue.py OUT.jsonl CAP_SECONDS V "0,1,2|3,4,5" ...
import sys, json, time, threading
sys.path.insert(0, '/home/claude/ref'); import refenc
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, cap, V = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
def capped_max(E, slot_list, cap):
    lits = []
    for (p, m) in slot_list: lits += [-p, m]
    n = len(slot_list); tot = ITotalizer(lits=lits, ubound=len(lits), top_id=E.n)
    S = Solver(name='glucose4', bootstrap_with=E.cl + tot.cnf.clauses, use_timer=True); t0 = time.time(); K = n; status = 'exact'
    while K > -n:
        rem = cap - (time.time() - t0)
        if rem <= 0: status = 'capped'; break
        timer = threading.Timer(rem, lambda: S.interrupt()); timer.start()
        r = S.solve_limited(assumptions=[-tot.rhs[n - K]] if n - K < len(lits) else [], expect_interrupt=True); timer.cancel(); S.clear_interrupt()
        if r is None: status = 'capped'; break
        if r: break
        K -= 1
    S.delete()
    return (K if status == 'exact' else None), status, K   # exact value, status, (for capped: K+1 is still open, K may be unproven)
def unsat_at(E, slot_list, K):
    lits = []
    for (p, m) in slot_list: lits += [-p, m]
    n = len(slot_list); tot = ITotalizer(lits=lits, ubound=len(lits), top_id=E.n)
    S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses); r = S.solve(assumptions=[-tot.rhs[n - K]] if n - K < len(lits) else []); S.delete(); return not r
for spec in sys.argv[4:]:
    t0 = time.time(); pieces = [tuple(int(x) % V for x in p.split(',')) for p in spec.split('|')]
    U = tuple(x for p in pieces for x in p); assert len(set(U)) == len(U)
    E, slots = refenc.build(V, U, 'T'); detail = []
    for A in pieces:
        EG, sG = refenc.build(V, A, 'G'); g, _ = refenc.maximise(EG, [sG[k] for k in sG])
        pl = [slots[(u, j)] for (u, j) in slots if u in A]
        refuted = not unsat_at(E, pl, g + 1)                      # SAT at g+1 would refute UG
        tw, _ = refenc.maximise(E, pl, upper=g) if not refuted else (None, None)
        detail.append({'piece': A, 'max_G(piece)': g, 'twisted_max_in_T(U)': tw, 'ok': not refuted})
    bound = sum(d['max_G(piece)'] for d in detail); allslots = [slots[k] for k in slots]
    U_ok = unsat_at(E, allslots, bound + 1)
    mT, status, Klast = capped_max(E, allslots, cap)
    r = {'V': V, 'pieces': detail, 'UG_bound': bound, 'max_T(U)': mT, 'max_T(U)_status': status, 'max_T(U)_lower_or_open': Klast,
         'S_U>=bound+1_UNSAT': U_ok, 'ok': U_ok and all(d['ok'] for d in detail), 'b': (V - 3) // 2, 'sec': round(time.time() - t0, 1)}
    print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
