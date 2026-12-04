
# direct_cpsat.py -- Fable 5.2, 2026-12-03.  Consistency check, independent of the chain: exact maximum of S = w_0 + w_1 + w_t on the FULL
# transfer instance (no assumption on any fan) with the referee's encoder rev.py and OR-tools CP-SAT (objective, proven OPTIMAL);
# every optimum is re-evaluated with refenc.py's evaluator.   Run: python3 -I direct_cpsat.py <dir with rev.py, refenc.py> out.jsonl Vmax
import sys, json, time
sys.path.insert(0, sys.argv[1])
import rev, refenc as rf
from ortools.sat.python import cp_model
def run(V, t):
    m = rev.Mdl(V, t); F = rev.F7(V, t)
    for j in range(V): m.relations(F | {j, (j + 1) % V})
    sl = [(u, j, m.slot(u, j)) for u in (0, 1, t) for j in rev.fanslots(V, u)]
    M = cp_model.CpModel(); X = [None] + [M.NewBoolVar('x%d' % i) for i in range(1, m.n + 1)]
    lit = lambda l: X[l] if l > 0 else X[-l].Not()
    for c in m.cl: M.AddBoolOr([lit(l) for l in c])
    M.Maximize(sum(X[p] - X[q] for (_, _, (p, q)) in sl))
    S = cp_model.CpSolver(); S.parameters.num_search_workers = 1; st = S.Solve(M); assert st == cp_model.OPTIMAL
    chi = {Sx: (1 if S.Value(X[v]) else -1) for Sx, v in m.vid.items()}
    w = [rf.ev_w(chi, V, u, N) for u, N in ((0, ()), (1, (0,)), (t, (0, 1)))]
    assert sum(w) == round(S.ObjectiveValue())
    return round(S.ObjectiveValue()), w
if __name__ == '__main__':
    out = open(sys.argv[2], 'w'); Vmax = int(sys.argv[3])
    for V in range(11, Vmax + 1, 2):
        b = (V - 3) // 2
        for t in range(4, V - 2):
            t0 = time.time(); mx, w = run(V, t)
            cls = 'even' if (t % 2 == 0 and 6 <= t <= V - 5) else ('odd' if (t % 2 == 1 and 5 <= t <= V - 4) else 'unclaimed')
            pred = {'even': 3 * b - 5, 'odd': 3 * b - 4}.get(cls)
            r = {'V': V, 't': t, 'b': b, 'class': cls, 'max_S': mx, 'w_0,w_1,w_t at optimum': w, 'd = b - w_t': b - w[2], 'theorem_bound': pred, 'equal': None if pred is None else mx == pred,
                 'encoder': 'rev', 'solver': 'CP-SAT OPTIMAL', 'sec': round(time.time() - t0, 1)}
            out.write(json.dumps(r) + '\n'); out.flush()
            print(V, t, cls, mx, pred, w, r['sec'], flush=True)
