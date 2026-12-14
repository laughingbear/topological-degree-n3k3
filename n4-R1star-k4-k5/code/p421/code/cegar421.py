"""cegar421.py -- P421 PH8: certificate-guided SAT enumeration of the crossing tables with U > B(n).
Loop: ask the solver for a chirotope with U >= B(n) + 1 whose crossing table is not yet excluded; read its table T; compute a maximum
packing of full 2x2 blocks (rows i, i+1; columns j, j+1; j >= i+3).  need = ceil((U - B(n)) / 2).
  * packing >= need: by Lemma G (batch-17 grid rule) every chirotope whose table contains these `need` blocks and has U <= B(n) + 2 need
    satisfies X <= U - 2 need <= B(n).  Exclude them all with ONE clause:  (some cell of the chosen blocks is absent) OR (U >= B(n)+2 need+1).
    The same with all p blocks and U <= B(n) + 2p.
  * otherwise the table is HARD: record it and exclude exactly this table.
'U >= m' literals: a totalizer over the NEGATED crossing indicators; G(m) := not rhs[L - m] implies (number of false indicators <= L - m),
i.e. U >= m, and can be set true whenever U >= m.  So a generalised clause removes only certified tables, and a hard table (packing < need)
is never removed by one.  When the solver answers UNSAT, every table with U > B(n) is certified or in the hard list."""
import itertools, time
from pysat.solvers import Solver
from pysat.card import ITotalizer
import sat421, lib421

def max_blocks(tab, pairs):
    Tset = {p for p, b in zip(pairs, tab) if b}
    blocks = [frozenset(((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))) for (i, j) in sorted(Tset)
              if j >= i + 3 and (i + 1, j) in Tset and (i, j + 1) in Tset and (i + 1, j + 1) in Tset]
    best = [[]]
    def rec(k, used, chosen):
        if len(chosen) + (len(blocks) - k) <= len(best[0]): return
        if k == len(blocks):
            if len(chosen) > len(best[0]): best[0] = list(chosen)
            return
        if not (blocks[k] & used): rec(k + 1, used | blocks[k], chosen + [blocks[k]])
        rec(k + 1, used, chosen)
    rec(0, frozenset(), [])
    return best[0]

def run(N, seconds=600, solver='cadical153', report=30, log=print):
    T, var, cl, ys, pairs = sat421.build(N, None, True); n = N - 1; Bn = lib421.B(n); Lh = len(ys)
    top = max(max(abs(l) for l in c) for c in cl)
    tot = ITotalizer(lits=[-y for y in ys], ubound=Lh, top_id=top); cl = cl + tot.cnf.clauses
    def G(m): return -tot.rhs[Lh - m]            # true => U >= m   (1 <= m <= Lh)
    yof = dict(zip(pairs, ys)); t0 = time.time(); hard = []; it = 0; ncl = 0; tl = t0; seenU = {}
    with Solver(name=solver, bootstrap_with=cl) as S:
        S.add_clause([G(Bn + 1)])
        while True:
            if time.time() - t0 > seconds: return dict(N=N, complete=False, hard=hard, iters=it, clauses=ncl, sec=time.time() - t0, pairs=pairs, seenU=seenU)
            if not S.solve(): break
            m = S.get_model(); tab = tuple(1 if m[y - 1] > 0 else 0 for y in ys); U = sum(tab); it += 1; seenU[U] = seenU.get(U, 0) + 1
            need = -(-(U - Bn) // 2); P = max_blocks(tab, pairs)
            if len(P) >= need:
                for Q in ({need, len(P)}):
                    cells = sorted(set(c for b in P[:Q] for c in b)); c = [-yof[x] for x in cells]
                    if Bn + 2 * Q + 1 <= Lh: c.append(G(Bn + 2 * Q + 1))
                    S.add_clause(c); ncl += 1
            else:
                hard.append(tab); S.add_clause([-y if b else y for y, b in zip(ys, tab)])
            if report and time.time() - tl > report:
                tl = time.time(); log('  ... N=%d: %d solver calls, %d hard tables, %.0f s' % (N, it, len(hard), tl - t0))
    return dict(N=N, complete=True, hard=hard, iters=it, clauses=ncl, sec=time.time() - t0, pairs=pairs, seenU=seenU)
