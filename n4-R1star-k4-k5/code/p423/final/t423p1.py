"""P423 (overnight, own code): exhaustive (E_LP) at N labels by level-stratified, certificate-guided SAT over crossing tables.
For each level u = B(n)+1, B(n)+2, ...: tables with exactly u crossing pairs.  A table holding `need` = ceil((u - B)/2) crossing-disjoint
full 2x2 blocks (Lemma G) is certified for every chirotope; the clause NOT(all 4*need indicators of those blocks) then removes every
table of level u that contains the same blocks.  Tables without such blocks are "hard": recorded and blocked one by one.
Hard tables: every chirotope is enumerated (SAT with the table fixed) and certified by the exact LP (lib420); a certified chirotope
removes, by one clause, every chirotope agreeing with it on all triples inside the 6-sets of the certificate's cells (same cells, same
orders, same iota on them => the same certificate is valid).
usage: python t423.py N [maxsec_per_level]   (cwd = folder with b422.py, p420/lib420.py)   -> out/t423_N.log, out/t423_N_hard.json"""
import sys, os, json, time, itertools, collections
sys.path.insert(0, '.'); sys.path.insert(0, 'p420')
from b422 import Enc, Bn, max_blocks
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np
from fractions import Fraction as Fr
import lib420
N = int(sys.argv[1]); n = N - 1; B = Bn(n)
L = open('out/t423_%d.log' % N, 'a')
def log(*a):
    s = time.strftime('%H:%M:%S ') + ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python t423.py ' + ' '.join(sys.argv[1:]))
E = Enc(N); ys = [E.y[p] for p in E.pairs]; nT = len(E.T)
def block_set(tab):
    T = {p for p, v in zip(E.pairs, tab) if v}
    blocks = [((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)) for (i, j) in E.pairs if j >= i + 3 and {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} <= T]
    if not blocks: return []
    P = sorted(T); ix = {p: k for k, p in enumerate(P)}; A = np.zeros((len(P), len(blocks)))
    for g, bl in enumerate(blocks):
        for p in bl: A[ix[p], g] = 1
    r = milp(-np.ones(len(blocks)), constraints=LinearConstraint(A, -np.inf, 1), integrality=np.ones(len(blocks)), bounds=Bounds(0, 1))
    return [blocks[g] for g in range(len(blocks)) if r.x[g] > 0.5]
hard_all = []; tot_tables_cert = 0
u = B + 1
while True:
    need = -(-(u - B) // 2)
    top = len(E.T) + len(ys)
    c1 = CardEnc.atleast(lits=ys, bound=u, top_id=top, encoding=EncType.seqcounter); top = max(top, c1.nv)
    c2 = CardEnc.atmost(lits=ys, bound=u, top_id=top, encoding=EncType.seqcounter)
    s = Solver(name='cadical153', bootstrap_with=E.cl + c1.clauses + c2.clauses)
    t0 = time.time(); ncert = 0; hard = []
    if not s.solve():
        log('level u = %d: UNSAT at once -> no table with U >= %d? checking atleast' % (u, u))
        s2 = Solver(name='cadical153', bootstrap_with=E.cl + CardEnc.atleast(lits=ys, bound=u, top_id=len(E.T) + len(ys), encoding=EncType.seqcounter).clauses)
        if not s2.solve(): log('no table with U >= %d: done with levels' % u); break
        u += 1; continue
    while True:
        M = set(v for v in s.get_model() if v > 0); tab = tuple(1 if E.y[p] in M else 0 for p in E.pairs)
        bl = block_set(tab)
        if len(bl) >= need:
            use = bl[:need]; s.add_clause([-E.y[p] for b in use for p in b]); ncert += 1
        else:
            hard.append(tab); s.add_clause([(-E.y[p] if v else E.y[p]) for p, v in zip(E.pairs, tab)])
        if not s.solve(): break
    tot_tables_cert += ncert; hard_all += hard
    log('level u = %d (need %d): %d block certificates, %d hard tables, %.0f s' % (u, need, ncert, len(hard), time.time() - t0))
    u += 1
json.dump(hard_all, open('out/t423_%d_hard.json' % N, 'w'))
log('t423p1: phase 1 only, exit'); sys.exit(0)
log('N = %d: hard tables %d (by U: %s)' % (N, len(hard_all), sorted(collections.Counter(sum(t) for t in hard_all).items())))
# hard tables: chirotopes, exact LP, certificate-guided blocking
s = Solver(name='cadical153', bootstrap_with=E.cl); nchi = 0; nsolve = 0; worst = None; bad = 0; t0 = time.time(); short = 0
trip_of_6 = {}
for T6 in itertools.combinations(range(N), 6): trip_of_6[T6] = [E.x[t] for t in itertools.combinations(T6, 3)]
for k, tab in enumerate(hard_all):
    assum = [(E.y[p] if v else -E.y[p]) for p, v in zip(E.pairs, tab)]
    while s.solve(assumptions=assum):
        nsolve += 1; Mod = s.get_model(); mask = E.mask(Mod)
        ch = lib420.Chi(N, mask); pos, H, cells = lib420.structure(ch); R = lib420.rows_of(cells)
        keys = sorted(pos); ix = {S: i for i, S in enumerate(keys)}; used6 = set(); nchi += 1
        if not R or len(H) <= B: bnd = Fr(len(H))
        else:
            import scipy.sparse as sp
            from scipy.optimize import linprog
            rr, cc, vv = [], [], []
            for r_, (ci, m) in enumerate(R):
                for sg in (1, -1):
                    for S, w in zip(m, lib420.BASE): rr.append(2 * r_ + (0 if sg > 0 else 1)); cc.append(ix[S]); vv.append(sg * w)
            A = sp.csr_matrix((vv, (rr, cc)), shape=(2 * len(R), len(keys))); c = np.zeros(len(keys))
            for S, io in H.items(): c[ix[S]] = io
            res = linprog(-c, A_ub=A, b_ub=2 * np.ones(A.shape[0]), bounds=[(-1, 1)] * len(keys), method='highs'); assert res.status == 0
            y = [max(Fr(-float(v)).limit_denominator(2000), Fr(0)) for v in res.ineqlin.marginals]
            resid = {S: Fr(io) for S, io in H.items()}
            for kk, yk in enumerate(y):
                if yk:
                    r_, sg = divmod(kk, 2); sg = 1 if sg == 0 else -1; used6.add(cells[R[r_][0]][0])
                    for S, w in zip(R[r_][1], lib420.BASE): resid[S] = resid.get(S, Fr(0)) - yk * sg * w
            bnd = 2 * sum(y) + sum(abs(v) for v in resid.values())
        if worst is None or bnd > worst[0]: worst = (bnd, hex(mask), len(H))
        lits = set()
        for T6 in used6: lits.update(trip_of_6[T6])
        if bnd > B:
            bad += 1; log('*** certified bound %s > %d on chi %s (U %d): blocking this chirotope only' % (bnd, B, hex(mask), len(H)))
            lits = set(range(1, nT + 1))
        Ms = set(Mod)
        s.add_clause([(-v if v in Ms else v) for v in sorted(lits)] + [-a for a in assum])
    if k % 50 == 0: log('  hard table %d/%d: chirotopes certified %d (solver calls %d), %.0f s' % (k + 1, len(hard_all), nchi, nsolve, time.time() - t0))
log('N = %d: hard-table chirotope classes certified %d (solver calls %d); max exact LP bound %s (chi %s, U %d); LP > B(n) = %d on %d; %.0f s'
    % (N, nchi, nsolve, worst[0] if worst else None, worst[1] if worst else None, worst[2] if worst else -1, B, bad, time.time() - t0))
