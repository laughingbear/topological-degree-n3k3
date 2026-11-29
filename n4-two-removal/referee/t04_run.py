"""Driver: python3 t04_run.py SOLVER LOGFILE  job job ...   job = V:mode:shift:d1,d2,...  (d may be 'all' = 0..D+1, 'sym' = -D-1..D+1)"""
import sys, time
sys.path.insert(0, '/home/claude/referee')
from ref_sat import build, solve
def D(V): return (V - 1) * (V - 3) // 8 if V % 2 else (V - 2) * (V - 4) // 8
solver, log = sys.argv[1], sys.argv[2]
for job in sys.argv[3:]:
    V, mode, shift, ds = job.split(':')
    V = int(V); shift = int(shift); b = (V - 3) // 2
    ds = list(range(0, D(V) + 2)) if ds == 'all' else list(range(-D(V) - 1, D(V) + 2)) if ds == 'sym' else [int(x) for x in ds.split(',')]
    for d in ds:
        t0 = time.time()
        E = build(V, mode, d, (V * (V - 3) // 2 + shift) if mode == 'sum' else b + shift)
        r, ts, _ = solve(E, solver)
        line = "REF V=%d mode=%s B=b%+d=%d d=%d solver=%s: %s  (vars %d, clauses %d, solve %.1fs, total %.1fs)" % (
            V, mode, shift, b + shift, d, solver, 'SAT' if r else 'UNSAT', E.nv, len(E.cl), ts, time.time() - t0)
        print(line, flush=True)
        open(log, 'a').write(line + '\n')
