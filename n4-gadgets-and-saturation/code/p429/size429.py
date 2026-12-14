"""P429 (Opus 5.5, 2026-12-13): sizing of (E_LP) at N = 14 with Lemma E as a table filter. Evidence/planning only.
Wrapper around the batch-20 referee's code (referee-batch20-2026-12-13.zip, 1ad73e91...705c), imported UNCHANGED from REF:
enc20.Enc, om20.Struct/Bn/need, levels20.max_packing, dend20.band_blocks.
usage (REF = folder of the referee's code, in the environment; N comes first because levels20 reads sys.argv[1] at import):
       REF=... python size429.py N stop lo hi         -> binary search of the largest u with SAT 'sum y >= u' (lines to stdout)
       REF=... python size429.py N level u cap OUT    -> one level (sum y = u), capped at cap seconds; one JSON line appended to OUT"""
import sys, os, json, time, threading
sys.path.insert(0, os.environ['REF'])
from pysat.solvers import Solver
from enc20 import Enc
from om20 import Struct, Bn, need
from levels20 import max_packing
from dend20 import band_blocks
N, mode = int(sys.argv[1]), sys.argv[2]; n = N - 1; B = Bn(n)
t0 = time.time(); e = Enc(N); out = e.totalizer(); tb = time.time() - t0
if mode == 'stop':
    lo, hi = int(sys.argv[3]), int(sys.argv[4])          # invariant: sum >= lo SAT is to be found; search u in [lo, hi]
    print('# command: python size429.py %d stop %d %d; N=%d n=%d B=%d; pairs %d; triples %d; build %.1fs; clauses %d'
          % (N, lo, hi, N, n, B, len(e.P), e.nt, tb, len(e.cl)), flush=True)
    best = None; unsat = None
    while lo <= hi:
        u = (lo + hi) // 2; t1 = time.time()
        with Solver(name='cadical195', bootstrap_with=e.cl + [[out[u - 1]]]) as s: r = s.solve(); M = s.get_model() if r else None
        if r:
            T = set(p for p in e.P if M[e.y[p] - 1] > 0); st = Struct(N, e.mask(M)); assert sorted(T) == st.table
            print('sum y >= %d: SAT (model U = %d) %.1fs' % (u, len(T), time.time() - t1), flush=True); best = max(best or 0, len(T)); lo = max(u, len(T)) + 1
        else:
            print('sum y >= %d: UNSAT %.1fs' % (u, time.time() - t1), flush=True); hi = u - 1; unsat = u if unsat is None else min(unsat, u)
    ok = unsat is not None and best is not None and unsat == best + 1
    print('largest U with a chirotope on %d labels: %s (%s)' % (N, best, 'stop formula sum y >= %d solved UNSAT' % unsat if ok
          else 'NOT CONFIRMED: no UNSAT stop formula at best+1 was solved; smallest UNSAT tested: %s' % unsat), flush=True)
    sys.exit(0)
u, cap, OUT = int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]; nd = need(u, n)
lev = [[out[u - 1]]] + ([[-out[u]]] if u < len(out) else [])
s = Solver(name='cadical195', bootstrap_with=e.cl + lev)
ncert = nhard = npassE = npassA = 0; tsat = tstr = 0.0; finished = False; t1 = time.time(); fails = {}
while True:
    if time.time() - t1 > cap: break                     # P429 NOTE 2: CaDiCaL has no interrupt; cap checked per model
    ta = time.time(); r = s.solve(); tsat += time.time() - ta
    if r is False: finished = True; break
    M = s.get_model(); T = set(p for p in e.P if M[e.y[p] - 1] > 0)
    ta = time.time(); st = Struct(N, e.mask(M)); assert sorted(T) == st.table and len(T) == u; tstr += time.time() - ta
    ch = max_packing(T)
    if len(ch) >= nd:
        c = [-e.y[p] for b in ch[:nd] for p in b]; ncert += 1
    else:
        c = [-e.y[p] if p in T else e.y[p] for p in e.P]; nhard += 1
        aL = sum(1 for (i, j) in T if i <= 2); aR = sum(1 for (i, j) in T if j >= n - 1)
        bL, bR = band_blocks(sorted(T), 'L', n), band_blocks(sorted(T), 'R', n)
        v = min(aL - 2 * bL, aR - 2 * bR); npassE += v <= n - 2; npassA += min(aL, aR) <= n - 2
        if v > n - 2: fails[v - (n - 2)] = fails.get(v - (n - 2), 0) + 1
    s.add_clause(c)
s.delete(); el = time.time() - t1
rec = {'N': N, 'u': u, 'need': nd, 'finished': finished, 'seconds': round(el, 1), 'build_s': round(tb, 1), 'sat_s': round(tsat, 1),
       'struct_s': round(tstr, 1), 'tables': ncert + nhard, 'block_cert': ncert, 'hard': nhard, 'hard_passE': npassE,
       'hard_pass_a_alone': npassA, 'hard_failE_by_excess': fails, 'rate_tables_per_s': round((ncert + nhard) / max(el, 1e-9), 3)}
open(OUT, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
