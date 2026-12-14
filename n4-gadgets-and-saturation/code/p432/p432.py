"""P432 (Opus 5.5): saturated chirotopes (Phi = U = B(n)) on N labels with class blocking. chi(012) = + (counts up to global sign).
usage:  python p432.py tables N OUT.json              -> all gadget-free tables with U = B(n) (b422 + CardEnc + block/R6 clauses)
        python p432.py run N TABLES.json P R OUT.jsonl  -> tables with index % P == R; one JSON line per table (resumable)
Free test of a chirotope: eta = iota on the crossing sets must be feasible in Q.  First propagation with provenance (6-sets used):
 a row (4 members of a cell, coefficients +-(1,-1,1,-1), |sum| <= 2) whose fixed members sum to |f| >= 4, or to |f| = 3 with its last
 member forced to the opposite sign, or two opposite forcings of one set -> NOT free; the chirotope's class (all chirotopes of this table
 agreeing on every triple inside the witness 6-sets) is blocked.  Else lib420 certificate < U -> not free (that chirotope only);
 else an exactly checked rational point -> FREE; else UNDECIDED (that chirotope only)."""
import sys, os, json, time, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p420'))
import lib420, b422
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
BASE = lib420.BASE
def gadgets(N, y):
    gad = []
    for i in range(1, N):
        for j in range(i + 3, N - 1):
            g = [(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)]
            if all(p in y for p in g): gad.append(g)
    for a in range(0, N - 5):
        for G in ([(1,3),(1,4),(1,5),(2,5)], [(1,3),(1,5),(2,4),(2,5)], [(1,4),(1,5),(2,4),(3,5)], [(1,4),(1,5),(2,5),(3,5)]):
            g = [(a + u, a + v) for u, v in G]
            if all(p in y for p in g): gad.append(g)
    return gad
def propagate(H, cells):
    """returns (conflict, prov) ; prov = frozenset of 6-sets used"""
    rows = []
    for T, order in cells:
        L = len(order)
        for idx in itertools.combinations(range(L), 4): rows.append((T, [order[k] for k in idx]))
    fixed = {S: (io, frozenset()) for S, io in H.items()}
    changed = True
    while changed:
        changed = False
        for T, mem in rows:
            f = 0; prov = {T}; free = []
            for S, c in zip(mem, BASE):
                if S in fixed: v, p = fixed[S]; f += c * v; prov |= p
                else: free.append((S, c))
            if abs(f) >= 4 or (abs(f) == 3 and len(free) == 0 and False):
                return True, frozenset(prov)
            if len(free) == 0:
                if abs(f) > 2: return True, frozenset(prov)
                continue
            if abs(f) - len(free) > 2: return True, frozenset(prov)      # even all free at their best cannot bring |sum| to <= 2
            if len(free) == 1 and abs(f) == 3:
                S, c = free[0]; val = -1 if f * c > 0 else 1            # need c*val = -sign(f)
                fixed[S] = (val, frozenset(prov)); changed = True
            for S, c in free:
                pass
        # opposite forcings are caught next pass: a set already fixed contributes its value; a row then sums to |f| >= 4 or > 2
    return False, None
def free_test(N, m):
    ch = lib420.Chi(N, m); pos, H, cells = lib420.structure(ch); U = len(H)
    conf, prov = propagate(H, cells)
    if conf: return 'notfree_class', U, prov
    R = lib420.rows_of(cells); ub, fl = lib420.lp_bound(N, pos, H, cells, R)
    if ub < U: return 'notfree_lp', U, None
    keys = sorted(pos); ix = {S: i for i, S in enumerate(keys)}; A = []
    for ci, mem in R:
        for sg in (1, -1):
            row = np.zeros(len(keys))
            for S, w in zip(mem, BASE): row[ix[S]] += sg * w
            A.append(row)
    bounds = [((H[S], H[S]) if S in H else (-1, 1)) for S in keys]
    res = linprog(np.zeros(len(keys)), A_ub=np.array(A) if A else None, b_ub=2 * np.ones(len(A)) if A else None, bounds=bounds, method='highs')
    if res.status == 0:
        for den in (1, 2, 6, 12, 60, 2520):
            x = [Fr(H[S]) if S in H else max(Fr(-1), min(Fr(1), Fr(v).limit_denominator(den))) for S, v in zip(keys, res.x)]
            if all(abs(sum(w * x[ix[S]] for S, w in zip(mem, BASE))) <= 2 for ci, mem in R): return 'free', U, None
    return 'undecided', U, None
if __name__ == '__main__':
    mode, N = sys.argv[1], int(sys.argv[2]); n = N - 1; B = lib420.Bn(n); e = b422.Enc(N); P = e.pairs; y = e.y
    if mode == 'tables':
        card = CardEnc.equals(lits=[y[p] for p in P], bound=B, top_id=e.top, encoding=EncType.seqcounter)
        gad = gadgets(N, y); s = Solver(name='cadical153', bootstrap_with=e.cl + card.clauses + [[-y[p] for p in g] for g in gad])
        out = []; t0 = time.time()
        while s.solve():
            M = s.get_model(); T = [p for p in P if M[y[p] - 1] > 0]; out.append(T); s.add_clause([-y[p] if p in T else y[p] for p in P])
        json.dump(out, open(sys.argv[3], 'w'))
        print(json.dumps({'N': N, 'B': B, 'gadget_clauses': len(gad), 'gadget_free_tables': len(out), 'seconds': round(time.time() - t0, 1)}), flush=True)
        sys.exit(0)
    TT = json.load(open(sys.argv[3])); Pn, Rr, OUT = int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    done = set()
    if os.path.exists(OUT):
        for ln in open(OUT):
            if ln.endswith('\n'): done.add(json.loads(ln)['k'])
    F = open(OUT, 'a'); t0 = time.time()
    trip = {t: v for t, v in e.x.items()}
    for k, T in enumerate(TT):
        if k % Pn != Rr or k in done: continue
        T = [tuple(p) for p in T]; assum = [[y[p]] if p in T else [-y[p]] for p in P]
        s = Solver(name='cadical153', bootstrap_with=e.cl + assum); cnt = {'calls': 0, 'notfree_class': 0, 'notfree_lp': 0, 'free': 0, 'undecided': 0}
        frees, und = [], []
        while s.solve():
            M = s.get_model(); m = e.mask(M); cnt['calls'] += 1
            r, U, prov = free_test(N, m); assert U == B; cnt[r] += 1
            if r == 'notfree_class':
                vs = sorted({trip[t] for W in prov for t in itertools.combinations(W, 3)})
                s.add_clause([-v if M[v - 1] > 0 else v for v in vs])
            else:
                if r == 'free': frees.append(hex(m))
                if r == 'undecided': und.append(hex(m))
                s.add_clause([-v if M[v - 1] > 0 else v for v in range(1, len(e.T) + 1)])
        s.delete()
        F.write(json.dumps({'k': k, 'table': T, 'counts': cnt, 'free': frees, 'undecided': und}) + '\n'); F.flush(); os.fsync(F.fileno())
    print('part %d of %d done, %.0f s' % (Rr, Pn, time.time() - t0), flush=True)
