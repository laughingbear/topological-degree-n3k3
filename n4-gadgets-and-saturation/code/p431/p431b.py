"""P431(B) (Opus 5.5): saturated chirotopes (Phi = U = B(n)) on N labels, chi(012) = + (so counted up to global sign).
usage: python p431b.py N CAPSECONDS OUT.jsonl     (cwd with b422.py and p420/lib420.py)
SAT (b422 + CardEnc equals B(n)) with clauses forbidding every Lemma-G block and every R6 gadget (G1, G2, G1', G2' at every shift):
a table containing one saves >= 2 on every chirotope (Lemma G; Lemma R6, P428, checked in P430), so it cannot be free.
Tables are enumerated (exact blocking); on each, every chirotope is enumerated and tested: lib420 certificate < U -> not free (proved);
otherwise an exact rational primal point with value U is required (then free, proved). Anything else is logged as UNDECIDED."""
import sys, time, json, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, '.'); sys.path.insert(0, 'p420')
import lib420, b422
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
N, CAP, OUT = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]; n = N - 1; B = lib420.Bn(n)
e = b422.Enc(N); P = e.pairs; y = e.y
card = CardEnc.equals(lits=[y[p] for p in P], bound=B, top_id=e.top, encoding=EncType.seqcounter)
cl = e.cl + card.clauses
gad = []
for i in range(1, N):
    for j in range(i + 3, N - 1):
        g = [(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)]
        if all(p in y for p in g): gad.append(('block', g))
for a in range(0, N - 5):
    for name, G in (('G1', [(1,3),(1,4),(1,5),(2,5)]), ('G2', [(1,3),(1,5),(2,4),(2,5)]), ("G2'", [(1,4),(1,5),(2,4),(3,5)]), ("G1'", [(1,4),(1,5),(2,5),(3,5)])):
        g = [(a + u, a + v) for u, v in G]
        if all(p in y for p in g): gad.append((name, g))
cl += [[-y[p] for p in g] for _, g in gad]
def free_test(m):
    ch = lib420.Chi(N, m); pos, H, cells = lib420.structure(ch); R = lib420.rows_of(cells); U = len(H)
    ub, fl = lib420.lp_bound(N, pos, H, cells, R)
    if ub < U: return False, U, ub
    keys = sorted(pos); ix = {S: i for i, S in enumerate(keys)}
    # candidate: eta = iota on crossing sets; others from an LP maximising nothing (feasibility) with crossing sets fixed
    A, b = [], []
    for ci, mem in R:
        for sg in (1, -1):
            row = np.zeros(len(keys))
            for S, w in zip(mem, lib420.BASE): row[ix[S]] += sg * w
            A.append(row); b.append(2)
    bounds = [((H[S], H[S]) if S in H else (-1, 1)) for S in keys]
    res = linprog(np.zeros(len(keys)), A_ub=np.array(A) if A else None, b_ub=np.array(b) if A else None, bounds=bounds, method='highs')
    if res.status != 0: return None, U, ub
    for den in (1, 2, 6, 12, 60, 2520):
        x = [Fr(H[S]) if S in H else max(Fr(-1), min(Fr(1), Fr(v).limit_denominator(den))) for S, v in zip(keys, res.x)]
        if all(abs(sum(w * x[ix[S]] for S, w in zip(mem, lib420.BASE))) <= 2 for ci, mem in R): return True, U, ub
    return None, U, ub
t0 = time.time(); s = Solver(name='cadical153', bootstrap_with=cl); ntab = nchi = 0; sat = []; und = 0; done = True
F = open(OUT, 'w')
while True:
    if time.time() - t0 > CAP: done = False; break
    if not s.solve(): break
    M = s.get_model(); T = [p for p in P if M[y[p] - 1] > 0]; ntab += 1
    assum = [y[p] if p in T else -y[p] for p in P]
    s2 = Solver(name='cadical153', bootstrap_with=e.cl + [[a] for a in assum]); k = 0; frees = []
    while s2.solve():
        M2 = s2.get_model(); m = e.mask(M2); k += 1; nchi += 1
        r, U, ub = free_test(m); assert U == B, (U, B)
        if r is None: und += 1
        if r: frees.append(hex(m))
        s2.add_clause([-v for v in M2[:len(e.T)]])
    s2.delete(); s.add_clause([-a for a in assum])
    F.write(json.dumps({'table': T, 'chirotopes': k, 'free': frees}) + '\n'); F.flush(); sat += [(T, f) for f in frees]
print(json.dumps({'N': N, 'B': B, 'gadget_clauses': len(gad), 'complete': done, 'seconds': round(time.time() - t0, 1),
                  'gadget_free_tables': ntab, 'chirotopes_tested': nchi, 'undecided': und, 'saturated': len(sat),
                  'saturated_tables': sorted({tuple(map(tuple, T)) for T, f in sat})}), flush=True)
